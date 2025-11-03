#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""
PDF文件合并工具 - 专业版
功能：选择多个PDF文件，按照顺序合并成一个PDF文件
"""

import io
import math
import re
import tkinter as tk
from tkinter import filedialog, messagebox, simpledialog, ttk
from pathlib import Path
import sys
import threading
from contextlib import suppress

try:
    from PyPDF2 import PdfWriter, PdfReader
except ImportError:
    try:
        from pypdf import PdfWriter, PdfReader
    except ImportError:
        messagebox.showerror("错误", "请先安装PyPDF2或pypdf库：\npip install PyPDF2\n或\npip install pypdf")
        sys.exit(1)


class PDFMergerApp:
    def __init__(self, root):
        self.root = root
        self.root.title("PDF Master - 专业PDF处理工具")
        self.root.geometry("1200x800")
        self.root.resizable(True, True)
        
        # 设置窗口最小尺寸
        self.root.minsize(1000, 600)
        
        # 专业级配色方案 (深色系)
        self.colors = {
            'bg_main': '#F8FAFC',          # 主背景-浅灰
            'bg_sidebar': '#1E293B',        # 侧边栏-深蓝灰
            'bg_card': '#FFFFFF',           # 卡片-白色
            'bg_card_hover': '#F1F5F9',     # 卡片悬停
            'bg_primary': '#3B82F6',        # 主色-蓝色
            'bg_primary_hover': '#2563EB',  # 主色悬停
            'bg_success': '#10B981',        # 成功-绿色
            'bg_warning': '#F59E0B',        # 警告-橙色
            'bg_danger': '#EF4444',         # 危险-红色
            'bg_info': '#06B6D4',           # 信息-青色
            'text_primary': '#0F172A',      # 主文字
            'text_secondary': '#64748B',    # 次要文字
            'text_light': '#94A3B8',        # 浅色文字
            'text_white': '#FFFFFF',        # 白色文字
            'border': '#E2E8F0',            # 边框
            'border_dark': '#CBD5E1',       # 深色边框
            'accent': '#8B5CF6',            # 强调色-紫色
            'accent_light': '#A78BFA'       # 浅紫色
        }
        
        # 设置窗口背景
        self.root.configure(bg=self.colors['bg_main'])
        
        # 应用数据
        self.pdf_files = []                              # PDF文件列表
        self.is_merging = False                          # 是否正在合并
        self.is_splitting = False                        # 是否正在分割
        self.current_mode = "merge"                      # 当前模式：merge/split/encrypt/watermark
        
        # 合并选项
        self.compress_enabled = tk.BooleanVar(value=False)  # 智能压缩选项（默认关闭以避免兼容问题）
        self.compression_warning_shown = False              # 压缩失败提示是否已显示
        self.segment_size_var = tk.StringVar(value="10")   # 分段合并每段文件数量（默认10个文件合成一个）
        
        # 分割选项
        self.split_mode = tk.StringVar(value="pages")      # 分割模式：pages/range/size
        self.split_pages = tk.StringVar(value="1")         # 每几页分割一次
        self.split_ranges_var = tk.StringVar(value="")     # 自定义范围设置
        self.split_size_var = tk.StringVar(value="5")      # 按大小分割目标（MB）
        self.split_file_path = None                         # 当前选择的待分割文件
        self.split_page_count = 0                           # 待分割文件页数
        self.split_file_size = 0                            # 待分割文件大小（字节）
        self.split_total_outputs = 0                        # 预估输出文件数量
        self.split_file_var = tk.StringVar(value="尚未选择PDF文件")
        self.split_detail_var = tk.StringVar(value="请选择一个PDF文件以查看详情。")
        self.split_plan_var = tk.StringVar(value="等待选择文件")
        self.split_last_output_dir = None                   # 记住上次输出目录
        self.split_scroll_canvas = None                     # 分割界面滚动画布
        self._split_mousewheel_bound = False                # 鼠标滚轮绑定状态
        self._split_mousewheel_events = ["<MouseWheel>", "<Button-4>", "<Button-5>"]

        # 加密选项
        self.is_encrypting = False                          # 是否正在加密
        self.encrypt_files = []                             # 待加密文件列表
        self.encrypt_password_var = tk.StringVar(value="")
        self.encrypt_confirm_var = tk.StringVar(value="")
        self.encrypt_owner_password_var = tk.StringVar(value="")
        self.encrypt_use_same_owner = tk.BooleanVar(value=True)
        self.encrypt_suffix_var = tk.StringVar(value="_secured")
        self.encrypt_output_dir = None                      # 自定义输出目录
        self.encrypt_output_dir_var = tk.StringVar(value="与源文件相同")
        self.encrypt_last_output_dir = None                 # 记住上次输出目录
        self.encrypt_stats_var = tk.StringVar(value="共 0 个文件")
        self.encrypt_hint_var = tk.StringVar(value="请设置密码并选择文件。")
        self.encrypt_password_visible = False               # 密码显示状态
        self.encrypt_owner_password_visible = False         # 权限密码显示状态
        self.encrypt_source_passwords = {}
        self._updating_owner_password = False
        self.encrypt_scroll_canvas = None
        self._encrypt_mousewheel_bound = False
        self._encrypt_mousewheel_events = ["<MouseWheel>", "<Button-4>", "<Button-5>"]

        # 监听加密参数变化
        self.encrypt_password_var.trace_add("write", self._on_encrypt_option_changed)
        self.encrypt_confirm_var.trace_add("write", self._on_encrypt_option_changed)
        self.encrypt_owner_password_var.trace_add("write", self._on_encrypt_option_changed)
        self.encrypt_use_same_owner.trace_add("write", self._on_encrypt_owner_option_changed)

        # 监听分割参数变化，以实时更新提示
        self.split_mode.trace_add("write", self._on_split_option_changed)
        self.split_pages.trace_add("write", self._on_split_option_changed)
        self.split_ranges_var.trace_add("write", self._on_split_option_changed)
        self.split_size_var.trace_add("write", self._on_split_option_changed)
        
        # 配置样式
        self.setup_styles()
        
        # 设置界面
        self.setup_ui()
        
    def setup_styles(self):
        """配置现代化样式"""
        style = ttk.Style()
        style.theme_use('clam')
        
        # 配置按钮样式
        style.configure('Primary.TButton',
                       font=('微软雅黑', 10, 'bold'),
                       padding=10)
        
        style.configure('Secondary.TButton',
                       font=('微软雅黑', 9),
                       padding=8)
        
        style.configure('Success.TButton',
                       font=('微软雅黑', 11, 'bold'),
                       padding=(15, 12))
        
        # 配置标签样式
        style.configure('Title.TLabel',
                       font=('微软雅黑', 24, 'bold'),
                       background=self.colors['bg_main'],
                       foreground=self.colors['text_primary'])
        
        style.configure('Subtitle.TLabel',
                       font=('微软雅黑', 11),
                       background=self.colors['bg_main'],
                        foreground=self.colors['text_secondary'])
        
        style.configure('CardTitle.TLabel',
                       font=('微软雅黑', 12, 'bold'),
                       background=self.colors['bg_card'],
                       foreground=self.colors['text_primary'])
        
    def setup_ui(self):
        """设置专业级用户界面"""
        # 创建顶部标题栏
        self.create_titlebar()
        
        # 创建主容器（左侧边栏 + 右侧主区域）
        main_container = tk.Frame(self.root, bg=self.colors['bg_main'])
        main_container.pack(fill=tk.BOTH, expand=True)
        
        # 左侧边栏（功能导航）
        self.create_sidebar(main_container)
        
        # 右侧主区域
        self.create_main_area(main_container)
    
    def _is_busy(self):
        """当前是否有耗时任务在执行"""
        return self.is_merging or self.is_splitting or self.is_encrypting

    def create_titlebar(self):
        """创建顶部标题栏"""
        titlebar = tk.Frame(self.root, bg=self.colors['bg_sidebar'], height=70)
        titlebar.pack(fill=tk.X, side=tk.TOP)
        titlebar.pack_propagate(False)
        
        # 标题容器
        title_container = tk.Frame(titlebar, bg=self.colors['bg_sidebar'])
        title_container.pack(fill=tk.BOTH, expand=True, padx=30, pady=15)
        
        # Logo和标题
        logo_title_frame = tk.Frame(title_container, bg=self.colors['bg_sidebar'])
        logo_title_frame.pack(side=tk.LEFT)
        
        # Logo图标
        logo_label = tk.Label(logo_title_frame,
                            text="📄",
                            font=('Segoe UI Emoji', 32),
                            bg=self.colors['bg_sidebar'],
                            fg=self.colors['text_white'])
        logo_label.pack(side=tk.LEFT, padx=(0, 15))
        
        # 标题文字容器
        title_text_frame = tk.Frame(logo_title_frame, bg=self.colors['bg_sidebar'])
        title_text_frame.pack(side=tk.LEFT)
        
        title_label = tk.Label(title_text_frame,
                              text="PDF Master",
                              font=('微软雅黑', 20, 'bold'),
                              bg=self.colors['bg_sidebar'],
                              fg=self.colors['text_white'])
        title_label.pack(anchor=tk.W)
        
        subtitle_label = tk.Label(title_text_frame,
                                 text="专业PDF处理工具",
                                 font=('微软雅黑', 10),
                                 bg=self.colors['bg_sidebar'],
                                 fg=self.colors['text_light'])
        subtitle_label.pack(anchor=tk.W)
        
        # 右侧信息显示
        info_frame = tk.Frame(title_container, bg=self.colors['bg_sidebar'])
        info_frame.pack(side=tk.RIGHT)
        
        self.file_count_label = tk.Label(info_frame,
                                         text="文件: 0",
                                         font=('微软雅黑', 11),
                                         bg=self.colors['bg_sidebar'],
                                         fg=self.colors['text_light'])
        self.file_count_label.pack(side=tk.RIGHT, padx=(20, 0))
    
    def create_sidebar(self, parent):
        """创建左侧边栏"""
        sidebar = tk.Frame(parent, bg=self.colors['bg_card'], width=250, relief=tk.FLAT, bd=1)
        sidebar.pack(side=tk.LEFT, fill=tk.Y)
        sidebar.pack_propagate(False)
        
        # 侧边栏内容容器
        sidebar_content = tk.Frame(sidebar, bg=self.colors['bg_card'], padx=15, pady=20)
        sidebar_content.pack(fill=tk.BOTH, expand=True)
        
        # 功能标题
        func_label = tk.Label(sidebar_content,
                             text="功能菜单",
                             font=('微软雅黑', 12, 'bold'),
                             bg=self.colors['bg_card'],
                             fg=self.colors['text_primary'])
        func_label.pack(anchor=tk.W, pady=(0, 15))
        
        # 功能按钮列表
        self.nav_buttons = {}
        
        # 合并PDF
        self.create_nav_button(sidebar_content, "merge", "🔗 合并PDF", 
                              "将多个PDF文件合并为一个", True)
        
        # 分割PDF
        self.create_nav_button(sidebar_content, "split", "✂️ 分割PDF", 
                              "将PDF文件拆分成多个")
        
        # PDF加密
        self.create_nav_button(sidebar_content, "encrypt", "🔒 加密PDF", 
                              "为PDF添加密码保护")
        
        # 添加水印
        self.create_nav_button(sidebar_content, "watermark", "💧 添加水印", 
                              "为PDF添加文字或图片水印")
        
        # 分隔线
        separator = tk.Frame(sidebar_content, bg=self.colors['border'], height=1)
        separator.pack(fill=tk.X, pady=20)
        
        # 工具选项
        tools_label = tk.Label(sidebar_content,
                              text="工具选项",
                              font=('微软雅黑', 12, 'bold'),
                              bg=self.colors['bg_card'],
                              fg=self.colors['text_primary'])
        tools_label.pack(anchor=tk.W, pady=(0, 15))
        
        # 设置按钮
        settings_btn = tk.Button(sidebar_content,
                                text="⚙️ 设置",
                                font=('微软雅黑', 10),
                                bg=self.colors['bg_card'],
                                fg=self.colors['text_secondary'],
                                relief=tk.FLAT,
                                cursor='hand2',
                                anchor=tk.W,
                                padx=15,
                                pady=10,
                                command=self.show_settings)
        settings_btn.pack(fill=tk.X, pady=(0, 5))
        
        # 关于按钮
        about_btn = tk.Button(sidebar_content,
                             text="ℹ️ 关于",
                             font=('微软雅黑', 10),
                             bg=self.colors['bg_card'],
                             fg=self.colors['text_secondary'],
                             relief=tk.FLAT,
                             cursor='hand2',
                             anchor=tk.W,
                             padx=15,
                             pady=10,
                             command=self.show_about)
        about_btn.pack(fill=tk.X)
    
    def create_nav_button(self, parent, mode_id, text, desc, selected=False):
        """创建导航按钮"""
        btn_frame = tk.Frame(parent, 
                            bg=self.colors['bg_primary'] if selected else self.colors['bg_card'],
                            relief=tk.FLAT)
        btn_frame.pack(fill=tk.X, pady=(0, 8))
        
        btn = tk.Button(btn_frame,
                       text=text,
                       font=('微软雅黑', 11, 'bold' if selected else 'normal'),
                       bg=self.colors['bg_primary'] if selected else self.colors['bg_card'],
                       fg=self.colors['text_white'] if selected else self.colors['text_primary'],
                       activebackground=self.colors['bg_primary_hover'] if selected else self.colors['bg_card_hover'],
                       activeforeground=self.colors['text_white'] if selected else self.colors['text_primary'],
                       relief=tk.FLAT,
                       cursor='hand2',
                       anchor=tk.W,
                       padx=15,
                       pady=12,
                       command=lambda: self.switch_mode(mode_id))
        btn.pack(fill=tk.X)
        
        # 描述文字
        if desc:
            desc_label = tk.Label(btn_frame,
                                 text=desc,
                                 font=('微软雅黑', 9),
                                 bg=self.colors['bg_primary'] if selected else self.colors['bg_card'],
                                 fg=self.colors['text_white'] if selected else self.colors['text_secondary'],
                                 anchor=tk.W)
            desc_label.pack(fill=tk.X, padx=15, pady=(0, 8))
        
        self.nav_buttons[mode_id] = (btn_frame, btn, desc_label if desc else None)
    
    def create_main_area(self, parent):
        """创建右侧主区域"""
        main_area = tk.Frame(parent, bg=self.colors['bg_main'])
        main_area.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True)
        
        # 主内容容器
        self.main_content = tk.Frame(main_area, bg=self.colors['bg_main'], padx=30, pady=30)
        self.main_content.pack(fill=tk.BOTH, expand=True)
        
        # 默认显示合并界面
        self.show_merge_ui()
    
    def switch_mode(self, mode_id):
        """切换功能模式"""
        if self._is_busy():
            messagebox.showwarning("提示", "正在处理中，请稍候...")
            return

        # 切换前解除滚动绑定，避免残留
        self._unbind_split_mousewheel()
        self._unbind_encrypt_mousewheel()

        self.current_mode = mode_id

        # 更新导航按钮状态
        for btn_id, (frame, btn, desc) in self.nav_buttons.items():
            selected = (btn_id == mode_id)
            frame.config(bg=self.colors['bg_primary'] if selected else self.colors['bg_card'])
            btn.config(
                bg=self.colors['bg_primary'] if selected else self.colors['bg_card'],
                fg=self.colors['text_white'] if selected else self.colors['text_primary'],
                font=('微软雅黑', 11, 'bold' if selected else 'normal')
            )
            if desc:
                desc.config(
                    bg=self.colors['bg_primary'] if selected else self.colors['bg_card'],
                    fg=self.colors['text_white'] if selected else self.colors['text_secondary']
                )

        # 清空主内容区
        for widget in self.main_content.winfo_children():
            widget.destroy()
        
        # 显示对应界面
        if mode_id == "merge":
            self.show_merge_ui()
        elif mode_id == "split":
            self.show_split_ui()
        elif mode_id == "encrypt":
            self.show_encrypt_ui()
        elif mode_id == "watermark":
            self.show_watermark_ui()
    
    def show_settings(self):
        """显示设置界面"""
        messagebox.showinfo("设置", "设置功能正在开发中...")
    
    def show_about(self):
        """显示关于界面"""
        messagebox.showinfo(
            "关于 PDF Master",
            "PDF Master - 专业PDF处理工具\n\n"
            "版本: 2.0.0\n"
            "开发: AI Assistant\n\n"
            "功能:\n"
            "• PDF合并\n"
            "• PDF分割\n"
            "• PDF加密\n"
            "• 添加水印\n\n"
            "© 2024 PDF Master"
        )
    
    def show_split_ui(self):
        """显示分割PDF界面"""
        # 页面标题
        header_frame = tk.Frame(self.main_content, bg=self.colors['bg_main'])
        header_frame.pack(fill=tk.X, pady=(0, 20))

        title_label = tk.Label(
            header_frame,
            text="✂️ PDF文件分割工具",
            font=('微软雅黑', 20, 'bold'),
            bg=self.colors['bg_main'],
            fg=self.colors['text_primary']
        )
        title_label.pack(anchor=tk.W)

        # 主体内容区域
        # 创建带滚动条的内容区域
        scroll_container = tk.Frame(self.main_content, bg=self.colors['bg_main'])
        scroll_container.pack(fill=tk.BOTH, expand=True, pady=(0, 18))

        canvas = tk.Canvas(
            scroll_container,
            bg=self.colors['bg_main'],
            highlightthickness=0,
            bd=0
        )
        canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        scrollbar = ttk.Scrollbar(scroll_container, orient=tk.VERTICAL, command=canvas.yview)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        canvas.configure(yscrollcommand=scrollbar.set)

        scrollable_frame = tk.Frame(canvas, bg=self.colors['bg_main'])
        scroll_window = canvas.create_window((0, 0), window=scrollable_frame, anchor='nw')

        def _configure_scroll_region(event):
            canvas.configure(scrollregion=canvas.bbox('all'))

        def _sync_canvas_width(event):
            canvas.itemconfig(scroll_window, width=event.width)

        scrollable_frame.bind('<Configure>', _configure_scroll_region)
        canvas.bind('<Configure>', _sync_canvas_width)

        scroll_container.bind('<Enter>', lambda e: self._bind_split_mousewheel(canvas))
        scroll_container.bind('<Leave>', lambda e: self._unbind_split_mousewheel())

        self.split_scroll_canvas = canvas

        content_frame = tk.Frame(scrollable_frame, bg=self.colors['bg_main'])
        content_frame.pack(fill=tk.BOTH, expand=True)

        # 左侧：文件选择卡片
        file_card = tk.Frame(
            content_frame,
            bg=self.colors['bg_card'],
            relief=tk.FLAT,
            bd=0,
            width=320
        )
        file_card.pack(side=tk.LEFT, fill=tk.BOTH, padx=(0, 18))
        file_card.pack_propagate(False)

        file_card_content = tk.Frame(file_card, bg=self.colors['bg_card'], padx=22, pady=24)
        file_card_content.pack(fill=tk.BOTH, expand=True)

        file_title = tk.Label(
            file_card_content,
            text="选择待分割的PDF",
            font=('微软雅黑', 12, 'bold'),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary']
        )
        file_title.pack(anchor=tk.W)

        file_desc = tk.Label(
            file_card_content,
            text="只需选择一个PDF文件，即可按照需求拆分成多个独立文件。",
            font=('微软雅黑', 10),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary'],
            wraplength=260,
            justify=tk.LEFT
        )
        file_desc.pack(anchor=tk.W, pady=(6, 16))

        button_group = tk.Frame(file_card_content, bg=self.colors['bg_card'])
        button_group.pack(fill=tk.X)

        select_button = tk.Button(
            button_group,
            text="📂 选择PDF文件",
            font=('微软雅黑', 10, 'bold'),
            bg=self.colors['bg_primary'],
            fg='white',
            activebackground=self.colors['bg_primary_hover'],
            activeforeground='white',
            relief=tk.FLAT,
            cursor='hand2',
            padx=18,
            pady=10,
            command=self.select_split_file
        )
        select_button.pack(fill=tk.X)

        clear_button = tk.Button(
            button_group,
            text="🧹 清除选择",
            font=('微软雅黑', 9),
            bg='#e4e7ed',
            fg=self.colors['text_primary'],
            activebackground=self.colors['border'],
            activeforeground=self.colors['text_primary'],
            relief=tk.FLAT,
            borderwidth=1,
            highlightthickness=0,
            cursor='hand2',
            padx=14,
            pady=8,
            command=self.clear_split_file
        )
        clear_button.pack(fill=tk.X, pady=(10, 0))

        file_info_frame = tk.Frame(file_card_content, bg=self.colors['bg_card'])
        file_info_frame.pack(fill=tk.BOTH, expand=True, pady=(22, 0))

        file_name_label = tk.Label(
            file_info_frame,
            textvariable=self.split_file_var,
            font=('微软雅黑', 10, 'bold'),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary'],
            wraplength=260,
            justify=tk.LEFT
        )
        file_name_label.pack(anchor=tk.W)

        file_detail_label = tk.Label(
            file_info_frame,
            textvariable=self.split_detail_var,
            font=('微软雅黑', 9),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary'],
            wraplength=260,
            justify=tk.LEFT
        )
        file_detail_label.pack(anchor=tk.W, pady=(6, 0))

        # 右侧：分割选项卡片
        option_card = tk.Frame(
            content_frame,
            bg=self.colors['bg_card'],
            relief=tk.FLAT,
            bd=0
        )
        option_card.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        option_content = tk.Frame(option_card, bg=self.colors['bg_card'], padx=26, pady=24)
        option_content.pack(fill=tk.BOTH, expand=True)

        option_header = tk.Label(
            option_content,
            text="分割方式",
            font=('微软雅黑', 12, 'bold'),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary']
        )
        option_header.pack(anchor=tk.W)

        option_hint = tk.Label(
            option_content,
            text="根据实际需求选择合适的拆分策略，系统会自动生成对应的输出文件。",
            font=('微软雅黑', 10),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary'],
            wraplength=520,
            justify=tk.LEFT
        )
        option_hint.pack(anchor=tk.W, pady=(6, 18))

        mode_frame = tk.Frame(option_content, bg=self.colors['bg_card'])
        mode_frame.pack(fill=tk.X)

        modes = [
            ("pages", "按固定页数分割", "例如输入 2，则每 2 页生成一个文件"),
            ("range", "按自定义页码分割", "使用 1-3,5,8-10 这种格式输入具体范围"),
            ("size", "按目标大小分割 (MB)", "根据文件大小自动拆分，适合控制输出体积")
        ]

        for value, text, desc in modes:
            radio_frame = tk.Frame(mode_frame, bg=self.colors['bg_card'])
            radio_frame.pack(fill=tk.X, pady=(0, 10))

            rb = tk.Radiobutton(
                radio_frame,
                text=text,
                value=value,
                variable=self.split_mode,
                font=('微软雅黑', 10, 'bold'),
                bg=self.colors['bg_card'],
                fg=self.colors['text_primary'],
                activebackground=self.colors['bg_card'],
                activeforeground=self.colors['text_primary'],
                selectcolor=self.colors['bg_card'],
                cursor='hand2',
                command=self._update_split_mode_visibility
            )
            rb.pack(anchor=tk.W)

            desc_label = tk.Label(
                radio_frame,
                text=desc,
                font=('微软雅黑', 9),
                bg=self.colors['bg_card'],
                fg=self.colors['text_secondary'],
                wraplength=480,
                justify=tk.LEFT
            )
            desc_label.pack(anchor=tk.W, padx=(26, 0), pady=(2, 0))

        # 分割模式具体配置
        self.split_option_frames = {}

        pages_frame = tk.Frame(option_content, bg=self.colors['bg_card'])
        pages_label = tk.Label(
            pages_frame,
            text="每个子文件包含的页数",
            font=('微软雅黑', 10, 'bold'),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary']
        )
        pages_label.pack(anchor=tk.W, pady=(4, 6))

        pages_entry_frame = tk.Frame(pages_frame, bg=self.colors['bg_card'])
        pages_entry_frame.pack(anchor=tk.W)

        self.split_pages_entry = tk.Entry(
            pages_entry_frame,
            textvariable=self.split_pages,
            width=8,
            font=('微软雅黑', 10)
        )
        self.split_pages_entry.pack(side=tk.LEFT)

        pages_unit = tk.Label(
            pages_entry_frame,
            text="页/份",
            font=('微软雅黑', 10),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary']
        )
        pages_unit.pack(side=tk.LEFT, padx=(6, 0))

        pages_hint = tk.Label(
            pages_frame,
            text="示例：输入 1 → 每页一个PDF；输入 5 → 每5页一个PDF。",
            font=('微软雅黑', 9),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary'],
            wraplength=480,
            justify=tk.LEFT
        )
        pages_hint.pack(anchor=tk.W, pady=(6, 0))

        self.split_option_frames['pages'] = pages_frame

        range_frame = tk.Frame(option_content, bg=self.colors['bg_card'])
        range_label = tk.Label(
            range_frame,
            text="自定义页码范围",
            font=('微软雅黑', 10, 'bold'),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary']
        )
        range_label.pack(anchor=tk.W, pady=(4, 6))

        self.split_ranges_entry = tk.Entry(
            range_frame,
            textvariable=self.split_ranges_var,
            width=42,
            font=('微软雅黑', 10)
        )
        self.split_ranges_entry.pack(anchor=tk.W)

        range_hint = tk.Label(
            range_frame,
            text="示例：1-3,4,6-9 → 生成三个PDF，分别包含页面 1-3、4、6-9。",
            font=('微软雅黑', 9),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary'],
            wraplength=480,
            justify=tk.LEFT
        )
        range_hint.pack(anchor=tk.W, pady=(6, 0))

        self.split_option_frames['range'] = range_frame

        size_frame = tk.Frame(option_content, bg=self.colors['bg_card'])
        size_label = tk.Label(
            size_frame,
            text="目标文件大小 (MB)",
            font=('微软雅黑', 10, 'bold'),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary']
        )
        size_label.pack(anchor=tk.W, pady=(4, 6))

        size_entry_frame = tk.Frame(size_frame, bg=self.colors['bg_card'])
        size_entry_frame.pack(anchor=tk.W)

        self.split_size_entry = tk.Entry(
            size_entry_frame,
            textvariable=self.split_size_var,
            width=8,
            font=('微软雅黑', 10)
        )
        self.split_size_entry.pack(side=tk.LEFT)

        size_unit = tk.Label(
            size_entry_frame,
            text="MB",
            font=('微软雅黑', 10),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary']
        )
        size_unit.pack(side=tk.LEFT, padx=(6, 0))

        size_hint = tk.Label(
            size_frame,
            text="系统会尽量保证每个输出文件不超过该大小（根据PDF内容可能略有误差）。",
            font=('微软雅黑', 9),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary'],
            wraplength=480,
            justify=tk.LEFT
        )
        size_hint.pack(anchor=tk.W, pady=(6, 0))

        self.split_option_frames['size'] = size_frame

        plan_frame = tk.Frame(option_content, bg=self.colors['bg_card'])
        plan_frame.pack(fill=tk.X, pady=(22, 0))

        plan_title = tk.Label(
            plan_frame,
            text="输出预估",
            font=('微软雅黑', 10, 'bold'),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary']
        )
        plan_title.pack(anchor=tk.W)

        plan_label = tk.Label(
            plan_frame,
            textvariable=self.split_plan_var,
            font=('微软雅黑', 9),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary'],
            wraplength=520,
            justify=tk.LEFT
        )
        plan_label.pack(anchor=tk.W, pady=(6, 0))

        # 底部：状态与操作
        footer_frame = tk.Frame(self.main_content, bg=self.colors['bg_main'])
        footer_frame.pack(fill=tk.X)

        self.progress_frame = tk.Frame(footer_frame, bg=self.colors['bg_main'])
        self.progress_frame.pack(fill=tk.X, pady=(0, 15))

        self.progress_label = tk.Label(
            self.progress_frame,
            text="",
            font=('微软雅黑', 10),
            bg=self.colors['bg_main'],
            fg=self.colors['text_secondary'],
            wraplength=820,
            justify=tk.LEFT
        )
        self.progress_label.pack(anchor=tk.W, fill=tk.X, padx=(0, 10))

        self.progress_bar = ttk.Progressbar(self.progress_frame, mode='determinate')
        self.progress_bar.pack(fill=tk.X, pady=(6, 0))
        self.progress_frame.pack_forget()

        status_frame = tk.Frame(footer_frame, bg=self.colors['bg_main'])
        status_frame.pack(fill=tk.X)

        self.status_label = tk.Label(
            status_frame,
            text="✨ 准备就绪",
            font=('微软雅黑', 11),
            bg=self.colors['bg_main'],
            fg=self.colors['text_secondary'],
            wraplength=600,
            justify=tk.LEFT
        )
        self.status_label.pack(side=tk.LEFT, fill=tk.X, expand=True)

        button_area = tk.Frame(status_frame, bg=self.colors['bg_main'])
        button_area.pack(side=tk.RIGHT)

        self.split_start_button = tk.Button(
            button_area,
            text="🚀 开始分割PDF",
            font=('微软雅黑', 13, 'bold'),
            bg=self.colors['bg_success'],
            fg='white',
            activebackground='#059669',
            activeforeground='white',
            relief=tk.FLAT,
            cursor='hand2',
            padx=36,
            pady=18,
            command=self.start_split,
            state=tk.DISABLED
        )
        self.split_start_button.pack()

        # 根据当前状态刷新界面
        self._update_split_mode_visibility()
        self._update_split_file_info()
        self._update_split_plan_preview()
        self._update_split_start_state()

    def select_split_file(self):
        """选择待分割的PDF文件"""
        if self._is_busy():
            messagebox.showwarning("提示", "当前正在处理其他任务，请稍候...")
            return

        file_path = filedialog.askopenfilename(
            title="选择要分割的PDF文件",
            filetypes=[("PDF文件", "*.pdf"), ("所有文件", "*.*")]
        )

        if not file_path:
            return

        is_valid, reason = self._validate_pdf_file(file_path)
        if not is_valid:
            messagebox.showerror("错误", f"无法加载该PDF文件：{reason}")
            return

        try:
            path = Path(file_path)
            file_size = path.stat().st_size
        except Exception as exc:
            messagebox.showerror("错误", f"无法读取文件信息：{exc}")
            return

        try:
            with open(path, 'rb') as fh:
                reader = PdfReader(fh, strict=False)
                page_count = len(reader.pages)
        except Exception as exc:
            messagebox.showerror("错误", f"读取PDF页数失败：{exc}")
            return

        if page_count == 0:
            messagebox.showerror("错误", "该PDF文件不包含任何页面，无法分割。")
            return

        self.split_file_path = path
        self.split_page_count = page_count
        self.split_file_size = file_size
        self.split_file_var.set(path.name)
        self.split_last_output_dir = path.parent

        self._update_split_file_info()
        self._update_split_plan_preview()
        self._update_split_start_state()

    def clear_split_file(self):
        """清除当前选择的分割文件"""
        if self._is_busy():
            messagebox.showwarning("提示", "当前正在处理任务，无法清除。")
            return

        self.split_file_path = None
        self.split_page_count = 0
        self.split_file_size = 0
        self.split_total_outputs = 0
        self.split_file_var.set("尚未选择PDF文件")
        self.split_detail_var.set("请选择一个PDF文件以查看详情。")
        self.split_plan_var.set("等待选择文件")

        self._update_split_start_state()

    def _on_split_option_changed(self, *args):
        """分割参数变更时的回调"""
        if not hasattr(self, 'split_option_frames'):
            return

        self._update_split_mode_visibility()
        self._update_split_plan_preview()
        self._update_split_start_state()

    def _update_split_mode_visibility(self):
        """根据选择显示对应的分割配置"""
        if not hasattr(self, 'split_option_frames'):
            return

        current_mode = self.split_mode.get()
        for mode, frame in self.split_option_frames.items():
            if mode == current_mode:
                frame.pack(fill=tk.X, pady=(10, 0))
            else:
                frame.pack_forget()

    def _update_split_file_info(self):
        """刷新选中文件的详细信息"""
        if not self.split_file_path:
            self.split_detail_var.set("请选择一个PDF文件以查看详情。")
            return

        size_str = self._format_size(self.split_file_size)
        detail = (
            f"📄 页数：{self.split_page_count} 页\n"
            f"💾 文件大小：{size_str}\n"
            f"📂 所在位置：{self.split_file_path.parent}"
        )
        self.split_detail_var.set(detail)

    def _calculate_split_plan(self):
        """根据当前配置计算分割计划"""
        if not self.split_file_path:
            return [], "请选择一个待分割的PDF文件。"

        total_pages = self.split_page_count
        if total_pages <= 0:
            return [], "无法读取PDF页数，请重新选择文件。"

        mode = self.split_mode.get()

        if mode == "pages":
            try:
                pages_per_file = int(self.split_pages.get().strip())
                if pages_per_file <= 0:
                    raise ValueError
            except Exception:
                return [], "请输入有效的每份页数（正整数）。"

            plan = []
            for start in range(1, total_pages + 1, pages_per_file):
                end = min(start + pages_per_file - 1, total_pages)
                plan.append((start, end))
            return plan, ""

        if mode == "range":
            ranges_text = self.split_ranges_var.get().strip()
            if not ranges_text:
                return [], "请输入要分割的页码范围，例如：1-3,5,8-10。"

            return self._parse_range_input(ranges_text, total_pages)

        if mode == "size":
            try:
                target_mb = float(self.split_size_var.get().strip())
            except Exception:
                return [], "请输入有效的目标大小（单位MB）。"

            if target_mb <= 0:
                return [], "目标大小需要是一个大于0的数字。"

            if self.split_file_size <= 0:
                return [], "无法获取PDF文件大小，无法按大小分割。"

            target_bytes = target_mb * 1024 * 1024
            avg_bytes_per_page = max(self.split_file_size / total_pages, 1)
            estimated_pages = max(int(target_bytes / avg_bytes_per_page), 1)

            plan = []
            for start in range(1, total_pages + 1, estimated_pages):
                end = min(start + estimated_pages - 1, total_pages)
                plan.append((start, end))

            if not plan:
                return [], "分割计划生成失败，请调整参数后重试。"

            return plan, ""

        return [], "未知的分割模式。"

    def _parse_range_input(self, text, total_pages):
        """解析用户输入的页码范围"""
        plan = []
        used_pages = set()

        for raw_part in text.split(','):
            part = raw_part.strip()
            if not part:
                continue

            if '-' in part:
                start_str, end_str = part.split('-', 1)
                try:
                    start = int(start_str.strip())
                    end = int(end_str.strip())
                except Exception:
                    return [], f"无法解析范围：{part}"
                if start > end:
                    start, end = end, start
            else:
                try:
                    start = end = int(part)
                except Exception:
                    return [], f"无法解析页码：{part}"

            if start < 1 or end > total_pages:
                return [], f"页码范围 {start}-{end} 超出有效范围 1-{total_pages}。"

            for page in range(start, end + 1):
                if page in used_pages:
                    return [], f"页码 {page} 在多个范围中重复，请检查输入。"
                used_pages.add(page)

            plan.append((start, end))

        if not plan:
            return [], "请输入有效的页码范围。"

        plan.sort(key=lambda item: item[0])
        return plan, ""

    def _update_split_plan_preview(self):
        """更新分割预估信息"""
        if not self.split_file_path:
            self.split_plan_var.set("等待选择文件")
            self.split_total_outputs = 0
            return

        plan, error = self._calculate_split_plan()

        if error:
            self.split_plan_var.set(f"⚠️ {error}")
            self.split_total_outputs = 0
            return

        self.split_total_outputs = len(plan)
        if not plan:
            self.split_plan_var.set("⚠️ 未生成有效的分割计划，请检查参数。")
            return

        lines = [f"预计生成 {len(plan)} 个PDF文件。"]

        preview_limit = 5
        for idx, (start, end) in enumerate(plan[:preview_limit], 1):
            page_count = end - start + 1
            lines.append(f"{idx}. 页码 {start}-{end}（共 {page_count} 页）")

        if len(plan) > preview_limit:
            lines.append("...")

        mode = self.split_mode.get()
        if mode == "size":
            try:
                target_mb = float(self.split_size_var.get().strip())
                lines.append(f"* 目标大小：约 {target_mb:.2f} MB/文件（实际结果可能略有偏差）")
            except Exception:
                pass

        self.split_plan_var.set("\n".join(lines))

    def _update_split_start_state(self):
        """根据当前状态启用或禁用开始按钮"""
        if not hasattr(self, 'split_start_button'):
            return

        if self.is_splitting:
            self.split_start_button.config(state=tk.DISABLED)
            return

        plan, error = self._calculate_split_plan()
        if self.split_file_path and plan and not error:
            self.split_start_button.config(state=tk.NORMAL)
        else:
            self.split_start_button.config(state=tk.DISABLED)

    def _bind_split_mousewheel(self, canvas):
        """在分割界面启用鼠标滚轮滚动"""
        self.split_scroll_canvas = canvas
        if self._split_mousewheel_bound:
            return

        for event_name in self._split_mousewheel_events:
            self.root.bind_all(event_name, self._on_split_mousewheel)

        self._split_mousewheel_bound = True

    def _unbind_split_mousewheel(self):
        """解除分割界面的滚轮绑定"""
        if not getattr(self, '_split_mousewheel_bound', False):
            return

        for event_name in getattr(self, '_split_mousewheel_events', []):
            self.root.unbind_all(event_name)

        self._split_mousewheel_bound = False

    def _on_split_mousewheel(self, event):
        """滚轮事件处理"""
        if not self.split_scroll_canvas:
            return

        if getattr(event, 'delta', 0):
            delta = -int(event.delta / 120) if event.delta else 0
            if delta:
                self.split_scroll_canvas.yview_scroll(delta, 'units')
        elif getattr(event, 'num', None) == 4:
            self.split_scroll_canvas.yview_scroll(-1, 'units')
        elif getattr(event, 'num', None) == 5:
            self.split_scroll_canvas.yview_scroll(1, 'units')

    def _bind_encrypt_mousewheel(self, canvas):
        """在加密界面启用鼠标滚轮滚动"""
        self.encrypt_scroll_canvas = canvas
        if self._encrypt_mousewheel_bound:
            return

        for event_name in self._encrypt_mousewheel_events:
            self.root.bind_all(event_name, self._on_encrypt_mousewheel)

        self._encrypt_mousewheel_bound = True

    def _unbind_encrypt_mousewheel(self):
        """解除加密界面的滚轮绑定"""
        if not getattr(self, '_encrypt_mousewheel_bound', False):
            return

        for event_name in getattr(self, '_encrypt_mousewheel_events', []):
            self.root.unbind_all(event_name)

        self._encrypt_mousewheel_bound = False

    def _on_encrypt_mousewheel(self, event):
        """加密界面滚轮事件处理"""
        if not self.encrypt_scroll_canvas:
            return

        if getattr(event, 'delta', 0):
            delta = -int(event.delta / 120) if event.delta else 0
            if delta:
                self.encrypt_scroll_canvas.yview_scroll(delta, 'units')
        elif getattr(event, 'num', None) == 4:
            self.encrypt_scroll_canvas.yview_scroll(-1, 'units')
        elif getattr(event, 'num', None) == 5:
            self.encrypt_scroll_canvas.yview_scroll(1, 'units')

    def start_split(self):
        """启动分割操作"""
        if self._is_busy():
            messagebox.showwarning("提示", "当前正在处理其他任务，请稍候...")
            return

        plan, error = self._calculate_split_plan()
        if error:
            messagebox.showwarning("参数不正确", error)
            return

        if not plan:
            messagebox.showwarning("提示", "没有可执行的分割计划，请检查参数。")
            return

        initial_dir = self.split_last_output_dir or (self.split_file_path.parent if self.split_file_path else None)
        output_dir = filedialog.askdirectory(title="选择输出文件夹", initialdir=initial_dir)
        if not output_dir:
            return

        base_default = self.split_file_path.stem if self.split_file_path else "split"
        base_name = simpledialog.askstring(
            "文件命名",
            "请输入输出文件的基础名称（将自动添加序号）",
            initialvalue=f"{base_default}_part"
        )

        if base_name is None:
            return

        sanitized_base = self._sanitize_filename(base_name, fallback="split")
        self.split_last_output_dir = Path(output_dir)

        thread = threading.Thread(
            target=self._split_pdf_thread,
            args=(plan, Path(output_dir), sanitized_base),
            daemon=True
        )
        thread.start()

    def _init_split_ui(self, total_outputs):
        """初始化分割UI状态"""
        self.is_splitting = True
        if hasattr(self, 'split_start_button'):
            self.split_start_button.config(state=tk.DISABLED)

        self.show_progress(True)
        self.progress_bar['value'] = 0
        self.progress_bar['maximum'] = max(total_outputs, 1) + 1
        self.update_status("✂️ 正在分割PDF文件...", "info")
        self.update_progress(0, "准备分割...")

    def _split_pdf_thread(self, plan, output_dir, base_name):
        """后台执行PDF分割"""
        try:
            total_outputs = len(plan)
            self.root.after(0, lambda: self._init_split_ui(total_outputs))

            source_path = self.split_file_path
            if not source_path:
                raise ValueError("未找到源PDF文件")

            with open(source_path, 'rb') as fh:
                reader = PdfReader(fh, strict=False)
                digits = len(str(total_outputs)) or 1
                results = []

                for index, (start, end) in enumerate(plan, 1):
                    writer = PdfWriter()
                    for page_number in range(start - 1, end):
                        writer.add_page(reader.pages[page_number])

                    output_path = self._generate_split_output_path(output_dir, base_name, index, digits)

                    with open(output_path, 'wb') as out_fh:
                        writer.add_metadata({'/Producer': 'PDF Master - Split'})
                        writer.write(out_fh)

                    size_bytes = output_path.stat().st_size
                    result = {
                        'path': output_path,
                        'start': start,
                        'end': end,
                        'pages': end - start + 1,
                        'size': size_bytes
                    }
                    results.append(result)

                    self.root.after(
                        0,
                        lambda idx=index,
                               total=total_outputs,
                               start_page=start,
                               end_page=end,
                               size=size_bytes,
                               name=output_path.name:
                            self._update_split_progress(idx, total, start_page, end_page, name, size)
                    )

            self.root.after(0, lambda: self._split_complete(results, output_dir))

        except Exception as exc:
            self.root.after(0, lambda err=str(exc): self._split_error(err))

    def _update_split_progress(self, current, total, start_page, end_page, output_name, size_bytes):
        """更新分割进度"""
        page_range = f"页码 {start_page}-{end_page}"
        size_str = self._format_size(size_bytes)
        progress_text = (
            f"正在生成第 {current}/{total} 个文件：{output_name}\n"
            f"包含 {page_range}，约 {size_str}"
        )
        self.update_progress(current, progress_text)
        self.update_status(f"✂️ 分割进度：{current}/{total}", "info")

    def _generate_split_output_path(self, output_dir, base_name, index, digits):
        """生成分割输出文件路径"""
        candidate = output_dir / f"{base_name}_{index:0{digits}d}.pdf"
        counter = 1
        while candidate.exists():
            candidate = output_dir / f"{base_name}_{index:0{digits}d}_{counter}.pdf"
            counter += 1
        return candidate

    def _split_complete(self, results, output_dir):
        """分割完成回调"""
        self.is_splitting = False
        if hasattr(self, 'split_start_button'):
            self.split_start_button.config(state=tk.NORMAL)

        self.update_progress(self.progress_bar['maximum'], "分割完成！")
        self.show_progress(False)

        if not results:
            self.update_status("⚠️ 未生成任何分割文件", "warning")
            messagebox.showwarning("提示", "没有生成任何分割文件。")
            return

        lines = ["PDF分割完成！", "", f"共生成 {len(results)} 个文件："]
        for idx, item in enumerate(results, 1):
            name = item['path'].name
            size_str = self._format_size(item['size'])
            lines.append(
                f"{idx}. {name} — 页码 {item['start']}-{item['end']}，{item['pages']} 页，{size_str}"
            )

        lines.extend(["", f"保存目录：{output_dir}"])

        messagebox.showinfo("✅ 分割完成", "\n".join(lines))
        self.update_status("✅ 分割完成", "success")

    def _split_error(self, error_message):
        """分割失败回调"""
        self.is_splitting = False
        if hasattr(self, 'split_start_button'):
            self.split_start_button.config(state=tk.NORMAL)

        self.show_progress(False)
        self.update_status(f"❌ 分割失败：{error_message}", "error")
        messagebox.showerror("分割失败", f"分割PDF时发生错误：\n{error_message}")
    
    def show_encrypt_ui(self):
        """显示加密PDF界面"""
        # 标题区域
        header_frame = tk.Frame(self.main_content, bg=self.colors['bg_main'])
        header_frame.pack(fill=tk.X, pady=(0, 20))

        title_label = tk.Label(
            header_frame,
            text="🔒 PDF文件加密工具",
            font=('微软雅黑', 20, 'bold'),
                bg=self.colors['bg_main'],
            fg=self.colors['text_primary']
        )
        title_label.pack(anchor=tk.W)

        # 主体内容容器（含滚动区域与底部固定操作区）
        body_container = tk.Frame(self.main_content, bg=self.colors['bg_main'])
        body_container.pack(fill=tk.BOTH, expand=True)

        footer_frame = tk.Frame(body_container, bg=self.colors['bg_main'])
        footer_frame.pack(fill=tk.X, side=tk.BOTTOM)

        scroll_container = tk.Frame(body_container, bg=self.colors['bg_main'])
        scroll_container.pack(fill=tk.BOTH, expand=True, pady=(0, 18), side=tk.TOP)

        canvas = tk.Canvas(
            scroll_container,
            bg=self.colors['bg_main'],
            highlightthickness=0,
            bd=0
        )
        canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        scrollbar = ttk.Scrollbar(scroll_container, orient=tk.VERTICAL, command=canvas.yview)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        canvas.configure(yscrollcommand=scrollbar.set)

        scrollable_frame = tk.Frame(canvas, bg=self.colors['bg_main'])
        scroll_window = canvas.create_window((0, 0), window=scrollable_frame, anchor='nw')

        def _configure_scroll_region(event):
            canvas.configure(scrollregion=canvas.bbox('all'))

        def _sync_canvas_width(event):
            canvas.itemconfig(scroll_window, width=event.width)

        scrollable_frame.bind('<Configure>', _configure_scroll_region)
        canvas.bind('<Configure>', _sync_canvas_width)

        scroll_container.bind('<Enter>', lambda e: self._bind_encrypt_mousewheel(canvas))
        scroll_container.bind('<Leave>', lambda e: self._unbind_encrypt_mousewheel())

        self.encrypt_scroll_canvas = canvas

        content_frame = tk.Frame(scrollable_frame, bg=self.colors['bg_main'])
        content_frame.pack(fill=tk.BOTH, expand=True)

        # 左侧：文件管理
        file_card = tk.Frame(
            content_frame,
            bg=self.colors['bg_card'],
            relief=tk.FLAT,
            bd=0,
            width=340
        )
        file_card.pack(side=tk.LEFT, fill=tk.BOTH, padx=(0, 18))
        file_card.pack_propagate(False)

        file_content = tk.Frame(file_card, bg=self.colors['bg_card'], padx=24, pady=24)
        file_content.pack(fill=tk.BOTH, expand=True)

        file_title = tk.Label(
            file_content,
            text="选择待加密的PDF",
            font=('微软雅黑', 12, 'bold'),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary']
        )
        file_title.pack(anchor=tk.W)

        file_desc = tk.Label(
            file_content,
            text="支持一次选择多个PDF文件，系统会按列表顺序逐个加密。",
            font=('微软雅黑', 10),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary'],
            wraplength=280,
            justify=tk.LEFT
        )
        file_desc.pack(anchor=tk.W, pady=(6, 18))

        button_frame = tk.Frame(file_content, bg=self.colors['bg_card'])
        button_frame.pack(fill=tk.X)

        self.encrypt_add_button = tk.Button(
            button_frame,
            text="📂 添加PDF文件",
            font=('微软雅黑', 10, 'bold'),
            bg=self.colors['bg_primary'],
            fg='white',
            activebackground=self.colors['bg_primary_hover'],
            activeforeground='white',
            relief=tk.FLAT,
            cursor='hand2',
            padx=20,
            pady=10,
            command=self.add_encrypt_files
        )
        self.encrypt_add_button.pack(fill=tk.X)

        secondary_button_row = tk.Frame(file_content, bg=self.colors['bg_card'])
        secondary_button_row.pack(fill=tk.X, pady=(12, 0))

        self.encrypt_remove_button = tk.Button(
            secondary_button_row,
            text="🗑️ 移除选中",
            font=('微软雅黑', 9),
            bg='#e4e7ed',
            fg=self.colors['text_primary'],
            activebackground=self.colors['border'],
            activeforeground=self.colors['text_primary'],
            relief=tk.FLAT,
            borderwidth=1,
            highlightthickness=0,
            cursor='hand2',
            padx=14,
            pady=8,
            command=self.remove_encrypt_selected
        )
        self.encrypt_remove_button.pack(side=tk.LEFT, fill=tk.X, expand=True)

        self.encrypt_clear_button = tk.Button(
            secondary_button_row,
            text="🧹 清空列表",
            font=('微软雅黑', 9),
            bg='#e4e7ed',
            fg=self.colors['text_primary'],
            activebackground=self.colors['border'],
            activeforeground=self.colors['text_primary'],
            relief=tk.FLAT,
            borderwidth=1,
            highlightthickness=0,
            cursor='hand2',
            padx=14,
            pady=8,
            command=self.clear_encrypt_files
        )
        self.encrypt_clear_button.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(10, 0))

        stats_label = tk.Label(
            file_content,
            textvariable=self.encrypt_stats_var,
            font=('微软雅黑', 10),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary']
        )
        stats_label.pack(anchor=tk.W, pady=(18, 8))

        list_container = tk.Frame(
            file_content,
            bg=self.colors['border'],
            relief=tk.FLAT,
            bd=1
        )
        list_container.pack(fill=tk.BOTH, expand=True)

        scroll_bar = ttk.Scrollbar(list_container)
        scroll_bar.pack(side=tk.RIGHT, fill=tk.Y)

        self.encrypt_listbox = tk.Listbox(
            list_container,
            yscrollcommand=scroll_bar.set,
            selectmode=tk.SINGLE,
            font=('微软雅黑', 10),
            bg='white',
            fg=self.colors['text_primary'],
            selectbackground=self.colors['bg_primary'],
            selectforeground='white',
            relief=tk.FLAT,
            bd=0,
            activestyle='none',
            highlightthickness=0
        )
        self.encrypt_listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scroll_bar.config(command=self.encrypt_listbox.yview)

        # 右侧：参数设置
        option_card = tk.Frame(
            content_frame,
            bg=self.colors['bg_card'],
            relief=tk.FLAT,
            bd=0
        )
        option_card.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        option_content = tk.Frame(option_card, bg=self.colors['bg_card'], padx=26, pady=24)
        option_content.pack(fill=tk.BOTH, expand=True)

        option_title = tk.Label(
            option_content,
            text="密码设置",
            font=('微软雅黑', 12, 'bold'),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary']
        )
        option_title.pack(anchor=tk.W)

        option_hint = tk.Label(
            option_content,
            text="设置用户密码用于打开PDF，可选权限密码用于限制打印、复制等操作。",
            font=('微软雅黑', 10),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary'],
            wraplength=520,
            justify=tk.LEFT
        )
        option_hint.pack(anchor=tk.W, pady=(6, 14))

        user_pwd_frame = tk.Frame(option_content, bg=self.colors['bg_card'])
        user_pwd_frame.pack(fill=tk.X)

        user_pwd_label = tk.Label(
            user_pwd_frame,
            text="用户密码 (打开PDF所需)",
            font=('微软雅黑', 10, 'bold'),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary']
        )
        user_pwd_label.pack(anchor=tk.W)

        user_pwd_row = tk.Frame(user_pwd_frame, bg=self.colors['bg_card'])
        user_pwd_row.pack(fill=tk.X, pady=(6, 0))

        self.encrypt_password_entry = tk.Entry(
            user_pwd_row,
            textvariable=self.encrypt_password_var,
            font=('微软雅黑', 10),
            show='*'
        )
        self.encrypt_password_entry.pack(side=tk.LEFT, fill=tk.X, expand=True)

        self.encrypt_password_toggle_btn = tk.Button(
            user_pwd_row,
            text="显示",
            font=('微软雅黑', 9),
            bg='#e2e8f0',
            fg=self.colors['text_primary'],
            activebackground=self.colors['border'],
            activeforeground=self.colors['text_primary'],
            relief=tk.FLAT,
            cursor='hand2',
            padx=12,
            command=self._toggle_encrypt_password_visibility
        )
        self.encrypt_password_toggle_btn.pack(side=tk.LEFT, padx=(8, 0))

        confirm_frame = tk.Frame(option_content, bg=self.colors['bg_card'])
        confirm_frame.pack(fill=tk.X, pady=(14, 0))

        confirm_label = tk.Label(
            confirm_frame,
            text="确认用户密码",
            font=('微软雅黑', 10, 'bold'),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary']
        )
        confirm_label.pack(anchor=tk.W)

        confirm_row = tk.Frame(confirm_frame, bg=self.colors['bg_card'])
        confirm_row.pack(fill=tk.X, pady=(6, 0))

        self.encrypt_confirm_entry = tk.Entry(
            confirm_row,
            textvariable=self.encrypt_confirm_var,
            font=('微软雅黑', 10),
            show='*'
        )
        self.encrypt_confirm_entry.pack(side=tk.LEFT, fill=tk.X, expand=True)

        self.encrypt_confirm_toggle_btn = tk.Button(
            confirm_row,
            text="显示",
            font=('微软雅黑', 9),
            bg='#e2e8f0',
            fg=self.colors['text_primary'],
            activebackground=self.colors['border'],
            activeforeground=self.colors['text_primary'],
            relief=tk.FLAT,
            cursor='hand2',
            padx=12,
            command=self._toggle_encrypt_password_visibility
        )
        self.encrypt_confirm_toggle_btn.pack(side=tk.LEFT, padx=(8, 0))

        owner_frame = tk.Frame(option_content, bg=self.colors['bg_card'])
        owner_frame.pack(fill=tk.X, pady=(18, 0))

        owner_header = tk.Frame(owner_frame, bg=self.colors['bg_card'])
        owner_header.pack(fill=tk.X)

        owner_label = tk.Label(
            owner_header,
            text="权限密码 (可选)",
            font=('微软雅黑', 10, 'bold'),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary']
        )
        owner_label.pack(side=tk.LEFT)

        self.encrypt_use_same_checkbox = tk.Checkbutton(
            owner_header,
            text="与用户密码相同",
            font=('微软雅黑', 9),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary'],
            activebackground=self.colors['bg_card'],
            activeforeground=self.colors['text_primary'],
            selectcolor=self.colors['bg_card'],
            variable=self.encrypt_use_same_owner,
            cursor='hand2',
            command=self._on_encrypt_owner_option_changed
        )
        self.encrypt_use_same_checkbox.pack(side=tk.RIGHT)

        owner_row = tk.Frame(owner_frame, bg=self.colors['bg_card'])
        owner_row.pack(fill=tk.X, pady=(6, 0))

        self.encrypt_owner_entry = tk.Entry(
            owner_row,
            textvariable=self.encrypt_owner_password_var,
            font=('微软雅黑', 10),
            show='*'
        )
        self.encrypt_owner_entry.pack(side=tk.LEFT, fill=tk.X, expand=True)

        self.encrypt_owner_toggle_btn = tk.Button(
            owner_row,
            text="显示",
            font=('微软雅黑', 9),
            bg='#e2e8f0',
            fg=self.colors['text_primary'],
            activebackground=self.colors['border'],
            activeforeground=self.colors['text_primary'],
            relief=tk.FLAT,
            cursor='hand2',
            padx=12,
            command=self._toggle_encrypt_owner_password_visibility
        )
        self.encrypt_owner_toggle_btn.pack(side=tk.LEFT, padx=(8, 0))

        owner_hint = tk.Label(
            owner_frame,
            text="权限密码用于限制打印、复制等操作。若希望完全禁止修改，可输入不同于用户密码的值。",
            font=('微软雅黑', 9),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary'],
            wraplength=520,
            justify=tk.LEFT
        )
        owner_hint.pack(anchor=tk.W, pady=(8, 0))

        self.encrypt_hint_label = tk.Label(
            option_content,
            textvariable=self.encrypt_hint_var,
            font=('微软雅黑', 9),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary'],
            wraplength=520,
            justify=tk.LEFT
        )
        self.encrypt_hint_label.pack(anchor=tk.W, pady=(18, 10))

        ttk.Separator(option_content, orient=tk.HORIZONTAL).pack(fill=tk.X, pady=(0, 18))

        output_title = tk.Label(
            option_content,
            text="输出设置",
            font=('微软雅黑', 12, 'bold'),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary']
        )
        output_title.pack(anchor=tk.W)

        suffix_frame = tk.Frame(option_content, bg=self.colors['bg_card'])
        suffix_frame.pack(fill=tk.X, pady=(12, 0))

        suffix_label = tk.Label(
            suffix_frame,
            text="文件名后缀",
            font=('微软雅黑', 10, 'bold'),
            bg=self.colors['bg_card'],
            fg=self.colors['text_primary']
        )
        suffix_label.pack(anchor=tk.W)

        suffix_row = tk.Frame(suffix_frame, bg=self.colors['bg_card'])
        suffix_row.pack(fill=tk.X, pady=(6, 0))

        self.encrypt_suffix_entry = tk.Entry(
            suffix_row,
            textvariable=self.encrypt_suffix_var,
            font=('微软雅黑', 10)
        )
        self.encrypt_suffix_entry.pack(fill=tk.X, expand=True)

        suffix_hint = tk.Label(
            suffix_frame,
            text="将追加在原文件名之后，默认使用 _secured，可自动避免覆盖源文件。",
            font=('微软雅黑', 9),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary'],
            wraplength=520,
            justify=tk.LEFT
        )
        suffix_hint.pack(anchor=tk.W, pady=(8, 0))

        output_frame = tk.Frame(option_content, bg=self.colors['bg_card'])
        output_frame.pack(fill=tk.X, pady=(18, 0))

        output_buttons = tk.Frame(output_frame, bg=self.colors['bg_card'])
        output_buttons.pack(fill=tk.X)

        self.encrypt_select_output_button = tk.Button(
            output_buttons,
            text="📁 选择输出文件夹",
            font=('微软雅黑', 9),
            bg='#e4e7ed',
            fg=self.colors['text_primary'],
            activebackground=self.colors['border'],
            activeforeground=self.colors['text_primary'],
            relief=tk.FLAT,
            borderwidth=1,
            highlightthickness=0,
            cursor='hand2',
            padx=16,
            pady=8,
            command=self.select_encrypt_output_dir
        )
        self.encrypt_select_output_button.pack(side=tk.LEFT, fill=tk.X, expand=True)

        self.encrypt_reset_output_button = tk.Button(
            output_buttons,
            text="↩️ 使用源文件夹",
            font=('微软雅黑', 9),
            bg='#e4e7ed',
            fg=self.colors['text_primary'],
            activebackground=self.colors['border'],
            activeforeground=self.colors['text_primary'],
            relief=tk.FLAT,
            borderwidth=1,
            highlightthickness=0,
            cursor='hand2',
            padx=16,
            pady=8,
            command=self.reset_encrypt_output_dir
        )
        self.encrypt_reset_output_button.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(10, 0))

        output_label = tk.Label(
            output_frame,
            textvariable=self.encrypt_output_dir_var,
            font=('微软雅黑', 9),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary'],
            wraplength=520,
            justify=tk.LEFT
        )
        output_label.pack(anchor=tk.W, pady=(10, 0))

        output_hint = tk.Label(
            output_frame,
            text="留空则输出到源文件所在文件夹，可为每个文件单独生成加密版本。",
            font=('微软雅黑', 9),
            bg=self.colors['bg_card'],
            fg=self.colors['text_secondary'],
            wraplength=520,
            justify=tk.LEFT
        )
        output_hint.pack(anchor=tk.W, pady=(6, 0))

        # 底部：状态与控制（固定在窗口底部）

        self.progress_frame = tk.Frame(footer_frame, bg=self.colors['bg_main'])
        self.progress_frame.pack(fill=tk.X, pady=(0, 12))

        self.progress_label = tk.Label(
            self.progress_frame,
            text="",
            font=('微软雅黑', 10),
                bg=self.colors['bg_main'],
            fg=self.colors['text_secondary'],
            wraplength=800,
            justify=tk.LEFT
        )
        self.progress_label.pack(anchor=tk.W, fill=tk.X, padx=(0, 10))

        self.progress_bar = ttk.Progressbar(self.progress_frame, mode='determinate')
        self.progress_bar.pack(fill=tk.X, pady=(6, 0))
        self.progress_frame.pack_forget()

        control_frame = tk.Frame(footer_frame, bg=self.colors['bg_main'])
        control_frame.pack(fill=tk.X)

        self.status_label = tk.Label(
            control_frame,
            text="✨ 准备就绪",
            font=('微软雅黑', 11),
            bg=self.colors['bg_main'],
            fg=self.colors['text_secondary'],
            wraplength=600,
            justify=tk.LEFT
        )
        self.status_label.pack(side=tk.LEFT, fill=tk.X, expand=True)

        self.encrypt_start_button = tk.Button(
            control_frame,
            text="🚀 开始批量加密",
            font=('微软雅黑', 13, 'bold'),
            bg=self.colors['bg_success'],
            fg='white',
            activebackground='#059669',
            activeforeground='white',
            relief=tk.FLAT,
            cursor='hand2',
            padx=32,
            pady=16,
            command=self.start_encrypt,
            state=tk.DISABLED
        )
        self.encrypt_start_button.pack(side=tk.RIGHT)

        # 初始化状态
        self._on_encrypt_owner_option_changed()
        self._update_encrypt_file_list()
        self.show_progress(False)
        self.update_status("✨ 准备就绪", "info")
        self._update_encrypt_button_state()
    
    def add_encrypt_files(self):
        """添加需要加密的PDF文件"""
        if self._is_busy():
            messagebox.showwarning("提示", "当前正在处理任务，请稍候...")
            return

        files = filedialog.askopenfilenames(
            title="选择待加密的PDF文件",
            filetypes=[("PDF文件", "*.pdf"), ("所有文件", "*.*")]
        )

        if not files:
            return

        invalid_files = []
        added_count = 0
        for file_path in files:
            if file_path in self.encrypt_files:
                continue
            is_valid, reason = self._validate_pdf_file(file_path)
            if not is_valid:
                invalid_files.append((file_path, reason))
                continue
            self.encrypt_files.append(file_path)
            added_count += 1

        if invalid_files:
            lines = ["部分文件无法添加："]
            for file_path, reason in invalid_files[:5]:
                lines.append(f"• {Path(file_path).name} — {reason}")
            if len(invalid_files) > 5:
                lines.append(f"... 其余 {len(invalid_files) - 5} 个文件已忽略")
            messagebox.showwarning("提示", "\n".join(lines))

        if added_count > 0:
            self.update_status(f"✅ 已添加 {added_count} 个文件", "success")
        elif not invalid_files:
            self.update_status("⚠️ 所选文件已存在于列表中", "warning")

        self._update_encrypt_file_list()
        self._update_encrypt_button_state()

    def remove_encrypt_selected(self):
        """移除选中的待加密文件"""
        if self._is_busy():
            messagebox.showwarning("提示", "当前正在处理任务，请稍候...")
            return

        if not hasattr(self, 'encrypt_listbox'):
            return

        selection = self.encrypt_listbox.curselection()
        if not selection:
            messagebox.showinfo("提示", "请先选择一个文件")
            return

        index = selection[0]
        removed = self.encrypt_files.pop(index)
        self.update_status(f"🗑️ 已移除: {Path(removed).name}", "info")
        self._update_encrypt_file_list()
        self._update_encrypt_button_state()

    def clear_encrypt_files(self):
        """清空加密文件列表"""
        if self._is_busy():
            messagebox.showwarning("提示", "当前正在处理任务，请稍候...")
            return

        if not self.encrypt_files:
            messagebox.showinfo("提示", "列表已经是空的")
            return

        if not messagebox.askyesno("确认", "确定要清空所有待加密文件吗？"):
            return

        self.encrypt_files.clear()
        self.update_status("✨ 列表已清空", "info")
        self._update_encrypt_file_list()
        self._update_encrypt_button_state()

    def select_encrypt_output_dir(self):
        """选择加密输出目录"""
        if self._is_busy():
            messagebox.showwarning("提示", "当前正在处理任务，请稍候...")
            return

        initial_dir = None
        if self.encrypt_last_output_dir:
            initial_dir = self.encrypt_last_output_dir
        elif self.encrypt_files:
            initial_dir = Path(self.encrypt_files[0]).parent

        directory = filedialog.askdirectory(
            title="选择输出文件夹",
            initialdir=initial_dir
        )

        if not directory:
            return

        try:
            output_path = Path(directory)
            output_path.mkdir(parents=True, exist_ok=True)
        except Exception as exc:
            messagebox.showerror("错误", f"无法使用该目录：{exc}")
            return

        self.encrypt_output_dir = output_path
        self.encrypt_last_output_dir = output_path
        self.encrypt_output_dir_var.set(str(output_path))
        self._update_encrypt_button_state()

    def reset_encrypt_output_dir(self):
        """重置输出目录为源文件位置"""
        if self._is_busy():
            messagebox.showwarning("提示", "当前正在处理任务，请稍候...")
            return

        self.encrypt_output_dir = None
        self.encrypt_output_dir_var.set("与源文件相同")
        self._update_encrypt_button_state()

    def _update_encrypt_file_list(self):
        """刷新待加密文件列表显示"""
        if hasattr(self, 'encrypt_listbox'):
            self.encrypt_listbox.delete(0, tk.END)
            for index, file_path in enumerate(self.encrypt_files, 1):
                path = Path(file_path)
                if path.exists():
                    try:
                        size_bytes = path.stat().st_size
                        size_str = self._format_size(size_bytes)
                    except Exception:
                        size_str = "未知大小"
                else:
                    size_str = "文件不存在"
                display_name = self._truncate_filename(path.name, max_length=54)
                self.encrypt_listbox.insert(tk.END, f"  {index:2d}. {display_name} ({size_str})")

        total_files = len(self.encrypt_files)
        total_size = 0
        for file_path in self.encrypt_files:
            with suppress(Exception):
                total_size += Path(file_path).stat().st_size

        stats_text = "共 0 个文件" if total_files == 0 else f"共 {total_files} 个文件 | 合计 {self._format_size(total_size)}"
        self.encrypt_stats_var.set(stats_text)

        if hasattr(self, 'file_count_label'):
            self.file_count_label.config(text=f"文件: {total_files}")

    def _set_encrypt_hint(self, message, status="info"):
        """更新加密参数提示信息"""
        self.encrypt_hint_var.set(message)
        if hasattr(self, 'encrypt_hint_label'):
            colors = {
                "info": self.colors['text_secondary'],
                "warning": self.colors['bg_warning'],
                "error": self.colors['bg_danger'],
                "success": self.colors['bg_success']
            }
            self.encrypt_hint_label.config(fg=colors.get(status, self.colors['text_secondary']))

    def _normalize_encrypt_suffix(self, suffix_text):
        """规范化文件名后缀，避免非法字符"""
        text = (suffix_text or "").strip()
        if not text:
            return "_secured"

        invalid_chars = '<>:"/\\|?*'
        normalized = ''.join('_' if ch in invalid_chars else ch for ch in text)
        normalized = normalized.replace(' ', '_')
        if not normalized.startswith('_'):
            normalized = '_' + normalized
        return normalized

    def _toggle_encrypt_password_visibility(self):
        """切换用户密码显示状态"""
        self.encrypt_password_visible = not self.encrypt_password_visible
        show_char = '' if self.encrypt_password_visible else '*'

        if hasattr(self, 'encrypt_password_entry'):
            self.encrypt_password_entry.config(show=show_char)
        if hasattr(self, 'encrypt_confirm_entry'):
            self.encrypt_confirm_entry.config(show=show_char)
        if hasattr(self, 'encrypt_password_toggle_btn'):
            self.encrypt_password_toggle_btn.config(text="隐藏" if self.encrypt_password_visible else "显示")
        if hasattr(self, 'encrypt_confirm_toggle_btn'):
            self.encrypt_confirm_toggle_btn.config(text="隐藏" if self.encrypt_password_visible else "显示")

    def _toggle_encrypt_owner_password_visibility(self):
        """切换权限密码显示状态"""
        self.encrypt_owner_password_visible = not self.encrypt_owner_password_visible
        show_char = '' if self.encrypt_owner_password_visible else '*'

        if hasattr(self, 'encrypt_owner_entry'):
            self.encrypt_owner_entry.config(show=show_char)
        if hasattr(self, 'encrypt_owner_toggle_btn'):
            text = "隐藏" if self.encrypt_owner_password_visible else "显示"
            state = tk.DISABLED if self.encrypt_use_same_owner.get() else tk.NORMAL
            self.encrypt_owner_toggle_btn.config(text=text, state=state)

    def _on_encrypt_option_changed(self, *args):
        """当密码参数变更时同步状态"""
        if self.encrypt_use_same_owner.get():
            if not self._updating_owner_password:
                self._updating_owner_password = True
                self.encrypt_owner_password_var.set(self.encrypt_password_var.get())
                self._updating_owner_password = False
        self._update_encrypt_button_state()

    def _on_encrypt_owner_option_changed(self, *args):
        """切换权限密码选项时的处理"""
        use_same = bool(self.encrypt_use_same_owner.get())
        if use_same:
            if not self._updating_owner_password:
                self._updating_owner_password = True
                self.encrypt_owner_password_var.set(self.encrypt_password_var.get())
                self._updating_owner_password = False
            if hasattr(self, 'encrypt_owner_entry'):
                self.encrypt_owner_password_visible = False
                self.encrypt_owner_entry.config(show='*')
            if hasattr(self, 'encrypt_owner_toggle_btn'):
                self.encrypt_owner_toggle_btn.config(text="显示")
        if hasattr(self, 'encrypt_owner_entry'):
            state = tk.DISABLED if use_same else tk.NORMAL
            self.encrypt_owner_entry.config(state=state)
        if hasattr(self, 'encrypt_owner_toggle_btn'):
            state = tk.DISABLED if use_same else tk.NORMAL
            self.encrypt_owner_toggle_btn.config(state=state)
        self._update_encrypt_button_state()

    def _validate_encrypt_passwords(self):
        """校验加密密码设置"""
        user_password = self.encrypt_password_var.get()
        confirm_password = self.encrypt_confirm_var.get()

        if not user_password:
            return False, "请输入用户密码。"
        if len(user_password) < 4:
            return False, "用户密码长度至少为 4 个字符。"
        if user_password != confirm_password:
            return False, "两次输入的用户密码不一致。"

        if self.encrypt_use_same_owner.get():
            return True, ""

        owner_password = self.encrypt_owner_password_var.get()
        if not owner_password:
            return False, "请输入权限密码，或勾选与用户密码相同。"
        if len(owner_password) < 4:
            return False, "权限密码长度至少为 4 个字符。"

        return True, ""

    def _update_encrypt_button_state(self):
        """更新加密按钮的可用状态"""
        if not hasattr(self, 'encrypt_start_button'):
            return

        has_files = bool(self.encrypt_files)
        valid_password, message = self._validate_encrypt_passwords()

        if self.is_encrypting:
            self.encrypt_start_button.config(state=tk.DISABLED)
        elif has_files and valid_password:
            self.encrypt_start_button.config(state=tk.NORMAL)
        else:
            self.encrypt_start_button.config(state=tk.DISABLED)

        if not has_files:
            self._set_encrypt_hint("请添加需要加密的PDF文件。", "info")
        elif not valid_password:
            self._set_encrypt_hint(message, "warning")
        else:
            self._set_encrypt_hint("✅ 参数校验通过，随时可以开始加密。", "success")

    def start_encrypt(self):
        """启动PDF加密流程"""
        if self._is_busy():
            messagebox.showwarning("提示", "当前正在处理其他任务，请稍候...")
            return

        if not self.encrypt_files:
            messagebox.showwarning("提示", "请先添加需要加密的PDF文件。")
            return

        valid_password, reason = self._validate_encrypt_passwords()
        if not valid_password:
            messagebox.showwarning("参数不正确", reason)
            return

        normalized_suffix = self._normalize_encrypt_suffix(self.encrypt_suffix_var.get())
        if normalized_suffix != self.encrypt_suffix_var.get():
            self.encrypt_suffix_var.set(normalized_suffix)

        output_base = self.encrypt_output_dir
        if output_base is not None:
            try:
                output_base = Path(output_base)
                output_base.mkdir(parents=True, exist_ok=True)
            except Exception as exc:
                messagebox.showerror("错误", f"无法创建输出目录：{exc}")
                return
        else:
            output_base = None

        tasks = []
        for file_path in self.encrypt_files:
            path = Path(file_path)
            if not path.exists():
                messagebox.showerror("错误", f"文件不存在：{path}")
                return

            is_valid, reason = self._validate_pdf_file(path)
            if not is_valid:
                messagebox.showerror("错误", f"无法处理文件 {path.name}：{reason}")
                return

            try:
                with open(path, 'rb') as fh:
                    reader = PdfReader(fh, strict=False)
                    source_password = None
                    if reader.is_encrypted:
                        while True:
                            password = self._prompt_pdf_password(path)
                            if password is None:
                                messagebox.showinfo("提示", "已取消加密任务。")
                                return
                            try:
                                result = reader.decrypt(password)
                            except Exception:
                                result = 0
                            if result:
                                source_password = password
                                break
                            else:
                                if not messagebox.askretrycancel("密码错误", f"无法解锁 {path.name}，请重试或取消。"):
                                    messagebox.showinfo("提示", "已取消加密任务。")
                                    return
                                fh.seek(0)
                                reader = PdfReader(fh, strict=False)
            except Exception as exc:
                messagebox.showerror("错误", f"读取文件 {path.name} 失败：{exc}")
                return

            output_dir = output_base or path.parent
            try:
                output_dir.mkdir(parents=True, exist_ok=True)
            except Exception as exc:
                messagebox.showerror("错误", f"创建输出目录失败：{exc}")
                return

            output_path = self._generate_encrypt_output_path(path, output_dir, normalized_suffix)
            tasks.append({
                'source': path,
                'output': output_path,
                'password': source_password
            })

        if not tasks:
            messagebox.showwarning("提示", "没有可处理的PDF文件。")
            return

        user_password = self.encrypt_password_var.get()
        owner_password = user_password if self.encrypt_use_same_owner.get() else self.encrypt_owner_password_var.get()

        self.is_encrypting = True
        self.encrypt_start_button.config(state=tk.DISABLED)
        self.update_status("🔒 正在准备加密...", "info")

        thread = threading.Thread(
            target=self._encrypt_thread,
            args=(tasks, user_password, owner_password),
            daemon=True
        )
        thread.start()

    def _init_encrypt_ui(self, total_files):
        """初始化加密进度UI"""
        self.show_progress(True)
        self.progress_bar['value'] = 0
        self.progress_bar['maximum'] = max(total_files, 1) + 1
        self.update_progress(0, "准备开始加密...")
        self.update_status("🔒 正在加密PDF文件...", "info")

    def _encrypt_thread(self, tasks, user_password, owner_password):
        """后台线程执行加密"""
        try:
            total = len(tasks)
            results = []
            errors = []

            self.root.after(0, lambda: self._init_encrypt_ui(total))

            for index, task in enumerate(tasks, 1):
                source_path = task['source']
                output_path = task['output']
                source_password = task['password']

                try:
                    info = self._encrypt_single_file(
                        source_path,
                        output_path,
                        user_password,
                        owner_password,
                        source_password
                    )
                    results.append(info)
                    self.root.after(
                        0,
                        lambda idx=index,
                               total_count=total,
                               src_name=source_path.name,
                               out_name=output_path.name,
                               page_count=info['pages']:
                            self._update_encrypt_progress(idx, total_count, src_name, out_name, page_count)
                    )
                except Exception as exc:
                    errors.append((source_path, str(exc)))
                    self.root.after(
                        0,
                        lambda idx=index,
                               total_count=total,
                               src_name=source_path.name,
                               error_message=str(exc):
                            self._update_encrypt_progress(idx, total_count, src_name, None, None, error_message)
                    )

            self.root.after(0, lambda: self._encrypt_complete(results, errors))

        except Exception as exc:
            self.root.after(0, lambda err=str(exc): self._encrypt_error(err))

    def _encrypt_single_file(self, source_path, output_path, user_password, owner_password, source_password=None):
        """加密单个PDF文件"""
        reader = None
        try:
            with open(source_path, 'rb') as fh:
                reader = PdfReader(fh, strict=False)
                if reader.is_encrypted:
                    decrypt_result = reader.decrypt(source_password or "")
                    if not decrypt_result:
                        raise ValueError("无法解密源PDF，请确认原始密码是否正确。")

                writer = PdfWriter()
                page_count = len(reader.pages)
                for page in reader.pages:
                    writer.add_page(page)

                with suppress(Exception):
                    if reader.metadata:
                        metadata = {}
                        for key, value in reader.metadata.items():
                            if isinstance(key, str) and isinstance(value, (str, int, float)):
                                metadata[key] = str(value)
                        if metadata:
                            writer.add_metadata(metadata)

                writer.add_metadata({'/Producer': 'PDF Master - Encrypt'})
                writer.encrypt(user_password, owner_password, use_128bit=True)

                output_path.parent.mkdir(parents=True, exist_ok=True)
                with open(output_path, 'wb') as out_fh:
                    writer.write(out_fh)

            size_bytes = output_path.stat().st_size
            return {
                'source': source_path,
                'output': output_path,
                'pages': page_count,
                'size': size_bytes
            }

        except Exception:
            if output_path.exists():
                with suppress(Exception):
                    if output_path.stat().st_size == 0:
                        output_path.unlink()
            raise

    def _update_encrypt_progress(self, current, total, source_name, output_name=None, pages=None, error_message=None):
        """在主线程中更新加密进度"""
        if error_message:
            progress_text = (
                f"处理第 {current}/{total} 个文件时失败：{source_name}\n"
                f"原因：{error_message}"
            )
            self.update_progress(current, progress_text)
            self.update_status(f"❌ 加密失败：{source_name}", "error")
        else:
            extra = f"输出：{output_name}" if output_name else ""
            page_text = f"共 {pages} 页" if pages is not None else ""
            details = "，".join(filter(None, [extra, page_text]))
            if details:
                details = "\n" + details
            progress_text = f"正在处理第 {current}/{total} 个文件：{source_name}{details}"
            self.update_progress(current, progress_text)
            self.update_status(f"🔒 加密进度 {current}/{total}", "info")

    def _encrypt_complete(self, results, errors):
        """加密流程完成"""
        self.is_encrypting = False
        self.show_progress(False)
        self._update_encrypt_button_state()

        if not results and errors:
            error_lines = ["加密失败，未生成任何文件。", "", "错误详情："]
            for path, reason in errors[:5]:
                error_lines.append(f"• {path.name} — {reason}")
            if len(errors) > 5:
                error_lines.append(f"... 其余 {len(errors) - 5} 个错误已省略")
            messagebox.showerror("❌ 加密失败", "\n".join(error_lines))
            self.update_status("❌ 加密失败", "error")
            return

        lines = ["加密完成！", ""]
        if results:
            lines.append(f"成功生成 {len(results)} 个文件：")
            for idx, item in enumerate(results, 1):
                lines.append(
                    f"{idx}. {item['output'].name} — {item['pages']} 页，{self._format_size(item['size'])}"
                )

        if errors:
            lines.extend(["", f"有 {len(errors)} 个文件处理失败："])
            for path, reason in errors[:5]:
                lines.append(f"• {path.name} — {reason}")
            if len(errors) > 5:
                lines.append(f"... 其余 {len(errors) - 5} 个错误已省略")

        message = "\n".join(lines)
        if errors:
            messagebox.showwarning("⚠️ 部分失败", message)
            self.update_status("⚠️ 加密完成（部分失败）", "warning")
        else:
            messagebox.showinfo("✅ 加密完成", message)
            self.update_status("✅ 加密完成", "success")

        self._update_encrypt_file_list()

    def _encrypt_error(self, error_message):
        """处理加密过程中的异常"""
        self.is_encrypting = False
        self.show_progress(False)
        self._update_encrypt_button_state()
        self.update_status(f"❌ 加密失败：{error_message}", "error")
        messagebox.showerror("加密失败", f"执行过程中出现异常：\n{error_message}")

    def _generate_encrypt_output_path(self, source_path, output_dir, suffix):
        """根据后缀生成加密输出路径，避免覆盖"""
        source_path = Path(source_path)
        output_dir = Path(output_dir)

        base_suffix = suffix or ""
        candidate = output_dir / f"{source_path.stem}{base_suffix}.pdf"

        if candidate.resolve() == source_path.resolve():
            base_suffix = suffix or "_secured"
            candidate = output_dir / f"{source_path.stem}{base_suffix}.pdf"

        counter = 1
        while candidate.exists():
            candidate = output_dir / f"{source_path.stem}{base_suffix}_{counter}.pdf"
            counter += 1

        return candidate

    def _prompt_pdf_password(self, path):
        """提示用户输入源PDF密码，返回密码或None"""
        while True:
            password = simpledialog.askstring(
                "输入PDF密码",
                f"文件 {Path(path).name} 已加密，请输入打开密码：",
                show='*'
            )
            if password is None:
                return None
            if password:
                return password
            if not messagebox.askretrycancel("提示", "密码不能为空，请重试。"):
                return None
    
    def show_watermark_ui(self):
        """显示水印PDF界面（占位）"""
        placeholder_frame = tk.Frame(self.main_content, bg=self.colors['bg_main'])
        placeholder_frame.pack(fill=tk.BOTH, expand=True)
        
        tk.Label(placeholder_frame,
                text="💧",
                font=('Segoe UI Emoji', 64),
                bg=self.colors['bg_main'],
                fg=self.colors['text_secondary']).pack(pady=(100, 20))
        
        tk.Label(placeholder_frame,
                text="添加水印功能",
                font=('微软雅黑', 24, 'bold'),
                bg=self.colors['bg_main'],
                fg=self.colors['text_primary']).pack()
        
        tk.Label(placeholder_frame,
                text="此功能正在开发中，敬请期待...",
                font=('微软雅黑', 12),
                bg=self.colors['bg_main'],
                fg=self.colors['text_secondary']).pack(pady=(10, 0))
    
    def show_merge_ui(self):
        """显示合并PDF界面"""
        # 页面标题
        header_frame = tk.Frame(self.main_content, bg=self.colors['bg_main'])
        header_frame.pack(fill=tk.X, pady=(0, 15))
        
        title_label = tk.Label(header_frame, 
                              text="📄 PDF文件合并工具",
                              font=('微软雅黑', 20, 'bold'),
                              bg=self.colors['bg_main'],
                              fg=self.colors['text_primary'])
        title_label.pack(anchor=tk.W)
        
        # 操作卡片与列表区域
        content_split = tk.Frame(self.main_content, bg=self.colors['bg_main'])
        content_split.pack(fill=tk.BOTH, expand=True, pady=(0, 18))

        # 文件操作卡片（左侧大约占 1/4 宽度）
        action_card = tk.Frame(content_split, bg=self.colors['bg_card'],
                               relief=tk.FLAT, bd=0, width=280)
        action_card.pack(side=tk.LEFT, fill=tk.BOTH, padx=(0, 18))
        action_card.pack_propagate(False)

        card_content = tk.Frame(action_card, bg=self.colors['bg_card'], padx=20, pady=20)
        card_content.pack(fill=tk.BOTH, expand=True)
        
        # 操作按钮区域
        button_label = tk.Label(card_content,
                               text="文件操作",
                               font=('微软雅黑', 10, 'bold'),
                               bg=self.colors['bg_card'],
                               fg=self.colors['text_primary'])
        button_label.pack(anchor=tk.W, pady=(0, 12))
        
        button_frame = tk.Frame(card_content, bg=self.colors['bg_card'])
        button_frame.pack(fill=tk.X)
        button_frame.columnconfigure(0, weight=1)
        button_frame.columnconfigure(1, weight=1)

        # 第一行：添加文件（独占一行）
        add_button = tk.Button(button_frame,
                              text="➕ 添加PDF文件",
                              font=('微软雅黑', 10, 'bold'),
                              bg=self.colors['bg_primary'],
                              fg='white',
                              activebackground=self.colors['bg_primary_hover'],
                              activeforeground='white',
                              relief=tk.FLAT,
                              cursor='hand2',
                              padx=20,
                              pady=10,
                              command=self.add_files)
        add_button.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 10))

        # 后续按钮，两列排列
        remove_button = tk.Button(button_frame,
                                 text="🗑️ 移除",
                                 font=('微软雅黑', 9),
                                 bg='#e4e7ed',
                                 fg=self.colors['text_primary'],
                                 activebackground=self.colors['border'],
                                 activeforeground=self.colors['text_primary'],
                                 relief=tk.FLAT,
                                 borderwidth=1,
                                 highlightthickness=0,
                                 cursor='hand2',
                                 padx=15,
                                 pady=8,
                                 command=self.remove_selected,
                                 highlightbackground=self.colors['border'],
                                 highlightcolor=self.colors['border'])
        remove_button.grid(row=1, column=0, sticky="ew", padx=(0, 6), pady=(0, 8))

        clear_button = tk.Button(button_frame,
                                text="🗑️ 清空",
                                font=('微软雅黑', 9),
                                bg='#e4e7ed',
                                fg=self.colors['text_primary'],
                                activebackground=self.colors['border'],
                                activeforeground=self.colors['text_primary'],
                                relief=tk.FLAT,
                                borderwidth=1,
                                highlightthickness=0,
                                cursor='hand2',
                                padx=15,
                                pady=8,
                                command=self.clear_list,
                                highlightbackground=self.colors['border'],
                                highlightcolor=self.colors['border'])
        clear_button.grid(row=1, column=1, sticky="ew", padx=(6, 0), pady=(0, 8))

        up_button = tk.Button(button_frame,
                             text="⬆️ 上移",
                             font=('微软雅黑', 9),
                             bg='#e4e7ed',
                             fg=self.colors['text_primary'],
                             activebackground=self.colors['border'],
                             activeforeground=self.colors['text_primary'],
                             relief=tk.FLAT,
                             borderwidth=1,
                             highlightthickness=0,
                             cursor='hand2',
                             padx=15,
                             pady=8,
                             command=self.move_up,
                             highlightbackground=self.colors['border'],
                             highlightcolor=self.colors['border'])
        up_button.grid(row=2, column=0, sticky="ew", padx=(0, 6))

        down_button = tk.Button(button_frame,
                               text="⬇️ 下移",
                               font=('微软雅黑', 9),
                               bg='#e4e7ed',
                               fg=self.colors['text_primary'],
                               activebackground=self.colors['border'],
                               activeforeground=self.colors['text_primary'],
                               relief=tk.FLAT,
                               borderwidth=1,
                               highlightthickness=0,
                               cursor='hand2',
                               padx=15,
                               pady=8,
                               command=self.move_down,
                               highlightbackground=self.colors['border'],
                               highlightcolor=self.colors['border'])
        down_button.grid(row=2, column=1, sticky="ew", padx=(6, 0))

        sort_button = tk.Button(button_frame,
                               text="🔤 按名称排序",
                               font=('微软雅黑', 9),
                               bg='#e4e7ed',
                               fg=self.colors['text_primary'],
                               activebackground=self.colors['border'],
                               activeforeground=self.colors['text_primary'],
                               relief=tk.FLAT,
                               borderwidth=1,
                               highlightthickness=0,
                               cursor='hand2',
                               padx=15,
                               pady=8,
                               command=self.sort_files_by_name,
                               highlightbackground=self.colors['border'],
                               highlightcolor=self.colors['border'])
        sort_button.grid(row=3, column=0, columnspan=2, sticky="ew", pady=(8, 0))
        
        # 文件列表卡片（右侧区域）
        list_card = tk.Frame(content_split, bg=self.colors['bg_card'],
                            relief=tk.FLAT, bd=0)
        list_card.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        
        list_card_content = tk.Frame(list_card, bg=self.colors['bg_card'], padx=25, pady=20)
        list_card_content.pack(fill=tk.BOTH, expand=True)
        
        # 列表标题和统计
        list_header = tk.Frame(list_card_content, bg=self.colors['bg_card'])
        list_header.pack(fill=tk.X, pady=(0, 12))
        
        list_title = tk.Label(list_header,
                             text="文件列表",
                             font=('微软雅黑', 12, 'bold'),
                             bg=self.colors['bg_card'],
                             fg=self.colors['text_primary'])
        list_title.pack(side=tk.LEFT)
        
        self.stats_label = tk.Label(list_header,
                                   text="共 0 个文件",
                                   font=('微软雅黑', 10),
                                   bg=self.colors['bg_card'],
                                   fg=self.colors['text_secondary'])
        self.stats_label.pack(side=tk.RIGHT)

        # 列表容器（带边框）
        list_container = tk.Frame(list_card_content,
                                 bg=self.colors['border'],
                                 relief=tk.FLAT,
                                 bd=1)
        list_container.pack(fill=tk.BOTH, expand=True)
        
        # 列表和滚动条
        scrollbar = ttk.Scrollbar(list_container)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        
        self.listbox = tk.Listbox(list_container,
                                 yscrollcommand=scrollbar.set,
                                 selectmode=tk.SINGLE,
                                 font=('微软雅黑', 10),
                                 bg='white',
                                 fg=self.colors['text_primary'],
                                 selectbackground=self.colors['bg_primary'],
                                 selectforeground='white',
                                 relief=tk.FLAT,
                                 bd=0,
                                 activestyle='none',
                                 highlightthickness=0)
        self.listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scrollbar.config(command=self.listbox.yview)
        
        # 底部操作区域
        footer_frame = tk.Frame(self.main_content, bg=self.colors['bg_main'])
        footer_frame.pack(fill=tk.X)
        
        # 进度条框架
        self.progress_frame = tk.Frame(footer_frame, bg=self.colors['bg_main'])
        self.progress_frame.pack(fill=tk.X, pady=(0, 15))
        
        self.progress_label = tk.Label(self.progress_frame,
                                      text="",
                                      font=('微软雅黑', 10),
                                      bg=self.colors['bg_main'],
                                      fg=self.colors['text_secondary'],
                                      wraplength=800,  # 设置自动换行宽度
                                      justify=tk.LEFT)  # 左对齐
        self.progress_label.pack(anchor=tk.W, fill=tk.X, padx=(0, 10))
        
        self.progress_bar = ttk.Progressbar(self.progress_frame,
                                           mode='determinate')
        self.progress_bar.pack(fill=tk.X, pady=(5, 0))
        self.progress_frame.pack_forget()  # 初始隐藏
        
        # 合并按钮和状态区域
        merge_frame = tk.Frame(footer_frame, bg=self.colors['bg_main'])
        merge_frame.pack(fill=tk.X, pady=(0, 10))
        
        # 左侧选项区域
        left_options = tk.Frame(merge_frame, bg=self.colors['bg_main'])
        left_options.pack(fill=tk.X, expand=True)
        
        # 状态标签
        self.status_label = tk.Label(left_options,
                                    text="✨ 准备就绪",
                                    font=('微软雅黑', 11),
                                    bg=self.colors['bg_main'],
                                    fg=self.colors['text_secondary'],
                                    wraplength=600,  # 设置自动换行宽度
                                    justify=tk.LEFT)
        self.status_label.pack(anchor=tk.W, pady=(0, 8), fill=tk.X)
        
        # 压缩选项
        compress_frame = tk.Frame(left_options, bg=self.colors['bg_main'])
        compress_frame.pack(anchor=tk.W)
        
        self.compress_checkbox = tk.Checkbutton(
            compress_frame,
            text="🔧 启用兼容压缩（谨慎使用）",
            variable=self.compress_enabled,
            font=('微软雅黑', 10),
            bg=self.colors['bg_main'],
            fg=self.colors['text_primary'],
            activebackground=self.colors['bg_main'],
            activeforeground=self.colors['text_primary'],
            selectcolor='white',
            cursor='hand2'
        )
        self.compress_checkbox.pack(side=tk.LEFT)
        
        compress_info = tk.Label(
            compress_frame,
            text="ℹ️",
            font=('微软雅黑', 10),
            bg=self.colors['bg_main'],
            fg=self.colors['text_secondary'],
            cursor='hand2'
        )
        compress_info.pack(side=tk.LEFT, padx=(5, 0))
        compress_info.bind(
            '<Button-1>',
            lambda e: messagebox.showinfo(
                "压缩说明",
                "该选项尝试压缩页面内容以减小体积，但可能与部分PDF不兼容，"
                "在少数情况下会导致页面变空白或报错。\n\n"
                "建议仅在确认文件兼容时再开启。如发现异常，可关闭此选项重新合并。"
            )
        )

        # 分段合并选项
        segment_frame = tk.Frame(left_options, bg=self.colors['bg_main'])
        segment_frame.pack(anchor=tk.W, pady=(16, 0), fill=tk.X)

        segment_label = tk.Label(
            segment_frame,
            text="分段合并：每段文件数",
            font=('微软雅黑', 10),
            bg=self.colors['bg_main'],
            fg=self.colors['text_primary']
        )
        segment_label.pack(side=tk.LEFT)

        self.segment_size_entry = tk.Entry(
            segment_frame,
            textvariable=self.segment_size_var,
            width=6,
            font=('微软雅黑', 10)
        )
        self.segment_size_entry.pack(side=tk.LEFT, padx=(8, 0))

        segment_hint = tk.Label(
            left_options,
            text="输入正整数，例如 3 表示每 3 个文件合并成一个",
            font=('微软雅黑', 9),
            bg=self.colors['bg_main'],
            fg=self.colors['text_secondary'],
            wraplength=480,
            justify=tk.LEFT
        )
        segment_hint.pack(anchor=tk.W, pady=(4, 0))
        
        # 合并按钮（大按钮，右侧对齐）
        button_row = tk.Frame(footer_frame, bg=self.colors['bg_main'])
        button_row.pack(fill=tk.X)
        button_row.columnconfigure(0, weight=1)
        button_row.columnconfigure(1, weight=1)

        self.merge_button = tk.Button(button_row,
                                     text="🚀 开始合并PDF",
                                     font=('微软雅黑', 13, 'bold'),
                                     bg=self.colors['bg_success'],
                                     fg='white',
                                     activebackground='#059669',
                                     activeforeground='white',
                                     relief=tk.FLAT,
                                     cursor='hand2',
                                     padx=35,
                                     pady=18,
                                     command=self.merge_pdfs,
                                     state=tk.DISABLED)
        self.merge_button.grid(row=0, column=0, sticky="ew", padx=(0, 12))

        self.segment_merge_button = tk.Button(
            button_row,
            text="📦 分段合并PDF",
            font=('微软雅黑', 13, 'bold'),
            bg=self.colors['bg_primary'],
            fg='white',
            activebackground=self.colors['bg_primary_hover'],
            activeforeground='white',
            relief=tk.FLAT,
            cursor='hand2',
            padx=35,
            pady=18,
            command=self.segment_merge_pdfs,
            state=tk.DISABLED
        )
        self.segment_merge_button.grid(row=0, column=1, sticky="ew")
        
        self.file_count_label_footer = tk.Label(
            button_row,
            text="已添加 0 个文件",
            font=('微软雅黑', 10),
            bg=self.colors['bg_main'],
            fg=self.colors['bg_success']
        )
        self.file_count_label_footer.grid(row=1, column=0, columnspan=2, sticky="w", pady=(10, 0))
    def add_files(self):
        """添加PDF文件"""
        if self._is_busy():
            messagebox.showwarning("提示", "正在合并中，请稍候...")
            return
            
        files = filedialog.askopenfilenames(
            title="选择PDF文件",
            filetypes=[("PDF文件", "*.pdf"), ("所有文件", "*.*")]
        )
        
        if files:
            # 对文件列表进行自然排序，确保顺序一致性
            def natural_sort_key(file_path):
                """生成自然排序的键"""
                file_name = Path(file_path).name
                parts = re.split(r'(\d+)', file_name)
                return [int(part) if part.isdigit() else part.lower() for part in parts]
            
            sorted_files = sorted(files, key=natural_sort_key)
            
            added_count = 0
            for file in sorted_files:
                if file not in self.pdf_files:
                    self.pdf_files.append(file)
                    added_count += 1

            if added_count > 0:
                self.update_listbox()
                self.update_status(f"✅ 已添加 {added_count} 个文件", "success")
            else:
                self.update_status("⚠️ 所选文件已存在", "warning")
    
    def remove_selected(self):
        """移除选中的文件"""
        if self._is_busy():
            messagebox.showwarning("提示", "正在合并中，请稍候...")
            return
            
        selection = self.listbox.curselection()
        if selection:
            index = selection[0]
            removed_file = self.pdf_files.pop(index)
            self.update_listbox()
            self.update_status(f"🗑️ 已移除: {Path(removed_file).name}", "info")
        else:
            messagebox.showwarning("提示", "请先选择一个要移除的文件")
    
    def clear_list(self):
        """清空文件列表"""
        if self._is_busy():
            messagebox.showwarning("提示", "正在合并中，请稍候...")
            return
            
        if self.pdf_files:
            if messagebox.askyesno("确认", "确定要清空所有文件吗？"):
                self.pdf_files.clear()
                self.update_listbox()
                self.update_status("✨ 列表已清空", "info")
        else:
            messagebox.showinfo("提示", "列表已经是空的")
    
    def move_up(self):
        """上移选中的文件"""
        if self._is_busy():
            return
            
        selection = self.listbox.curselection()
        if selection:
            index = selection[0]
            if index > 0:
                self.pdf_files[index], self.pdf_files[index - 1] = \
                    self.pdf_files[index - 1], self.pdf_files[index]
                self.update_listbox()
                self.listbox.selection_set(index - 1)
                self.listbox.see(index - 1)
    
    def move_down(self):
        """下移选中的文件"""
        if self._is_busy():
            return
            
        selection = self.listbox.curselection()
        if selection:
            index = selection[0]
            if index < len(self.pdf_files) - 1:
                self.pdf_files[index], self.pdf_files[index + 1] = \
                    self.pdf_files[index + 1], self.pdf_files[index]
                self.update_listbox()
                self.listbox.selection_set(index + 1)
                self.listbox.see(index + 1)
    
    def sort_files_by_name(self):
        """按文件名自然排序"""
        if self._is_busy():
            messagebox.showwarning("提示", "正在合并中，请稍候...")
            return
        
        if not self.pdf_files:
            messagebox.showinfo("提示", "列表为空，无需排序")
            return
        
        # 使用自然排序（正确处理文件名中的数字）
        def natural_sort_key(file_path):
            """生成自然排序的键"""
            # 获取文件名（不含路径）
            file_name = Path(file_path).name
            # 分割数字和非数字部分
            parts = re.split(r'(\d+)', file_name)
            # 将数字部分转换为整数，非数字部分转为小写
            return [int(part) if part.isdigit() else part.lower() for part in parts]
        
        # 排序
        self.pdf_files.sort(key=natural_sort_key)
        self.update_listbox()
        self.update_status("✅ 已按文件名排序", "success")
    
    def update_listbox(self):
        """更新列表显示"""
        self.listbox.delete(0, tk.END)
        for i, file_path in enumerate(self.pdf_files, 1):
            file_name = Path(file_path).name
            file_size = Path(file_path).stat().st_size / 1024  # KB
            size_str = f"{file_size:.1f} KB" if file_size < 1024 else f"{file_size/1024:.2f} MB"
            self.listbox.insert(tk.END, f"  {i:2d}. {file_name:60s} ({size_str})")
        
        # 更新统计信息
        count = len(self.pdf_files)
        self.stats_label.config(text=f"共 {count} 个文件" if count > 0 else "共 0 个文件")
        if hasattr(self, 'file_count_label_footer'):
            self.file_count_label_footer.config(text=f"已添加 {count} 个文件" if count else "已添加 0 个文件")
        
        # 更新合并按钮状态
        if self.pdf_files and not self._is_busy():
            self.merge_button.config(state=tk.NORMAL)
        else:
            self.merge_button.config(state=tk.DISABLED)

        if hasattr(self, 'segment_merge_button'):
            if self.pdf_files and not self._is_busy():
                self.segment_merge_button.config(state=tk.NORMAL)
            else:
                self.segment_merge_button.config(state=tk.DISABLED)
    
    def update_status(self, message, status_type="info"):
        """更新状态标签
        
        Args:
            message: 状态消息
            status_type: 状态类型 ("info", "success", "warning", "error")
        """
        colors = {
            "info": self.colors['text_secondary'],
            "success": self.colors['bg_success'],
            "warning": self.colors['bg_warning'],
            "error": self.colors['bg_danger']
        }
        self.status_label.config(text=message, fg=colors.get(status_type, self.colors['text_secondary']))
        self.root.update_idletasks()
    
    def show_progress(self, show=True):
        """显示或隐藏进度条"""
        if show:
            self.progress_frame.pack(fill=tk.X, pady=(0, 15))
        else:
            self.progress_frame.pack_forget()
    
    def update_progress(self, value, text=""):
        """更新进度条"""
        self.progress_bar['value'] = value
        if text:
            self.progress_label.config(text=text)
        self.root.update_idletasks()
    
    def merge_pdfs(self):
        """合并PDF文件"""
        if not self.pdf_files:
            messagebox.showwarning("警告", "请先添加PDF文件")
            return
        
        if self._is_busy():
            return
        
        # 选择保存位置
        output_file = filedialog.asksaveasfilename(
            title="保存合并后的PDF文件",
            defaultextension=".pdf",
            filetypes=[("PDF文件", "*.pdf"), ("所有文件", "*.*")]
        )
        
        if not output_file:
            return
        
        # 在新线程中执行合并操作，避免界面冻结
        thread = threading.Thread(target=self._merge_pdfs_thread, args=(output_file,), daemon=True)
        thread.start()
    
    def segment_merge_pdfs(self):
        """分段合并PDF文件"""
        if not self.pdf_files:
            messagebox.showwarning("警告", "请先添加PDF文件")
            return

        if self._is_busy():
            return

        segment_size_str = self.segment_size_var.get().strip()

        try:
            segment_size = int(segment_size_str)
            if segment_size <= 0:
                raise ValueError
        except (TypeError, ValueError):
            messagebox.showerror("错误", "请输入有效的每段文件数量（正整数）")
            self.segment_size_var.set("10")
            if hasattr(self, 'segment_size_entry'):
                self.segment_size_entry.focus_set()
            return

        total_files = len(self.pdf_files)
        total_segments = (total_files + segment_size - 1) // segment_size
        if total_segments == 0:
            messagebox.showwarning("警告", "没有文件可供分段合并")
            return

        output_dir = filedialog.askdirectory(title="选择保存分段合并文件的文件夹")
        if not output_dir:
            return

        default_base = Path(self.pdf_files[0]).stem if self.pdf_files else "Merged"
        base_name = simpledialog.askstring(
            "文件命名",
            "请输入输出文件的基础名称（将自动加上序号）",
            initialvalue=f"{default_base}_merged"
        )

        if base_name is None:
            return

        sanitized_base = self._sanitize_filename(base_name, fallback="Merged")

        thread = threading.Thread(
            target=self._segment_merge_thread,
            args=(Path(output_dir), sanitized_base, segment_size, total_segments),
            daemon=True
        )
        thread.start()

    def _merge_pdfs_thread(self, output_file):
        """在后台线程中执行合并操作"""
        try:
            # 在主线程中初始化UI状态
            self.root.after(0, self._init_merge_ui)
            
            # 普通模式合并
            self._merge_normal_mode(output_file)
            
        except Exception as e:
            # 在主线程中显示错误
            self.root.after(0, lambda err=str(e): self._merge_error(err))
    
    def _segment_merge_thread(self, output_dir, base_name, segment_size, total_segments):
        """在后台线程中执行分段合并"""
        try:
            self.root.after(0, lambda: self._init_segment_merge_ui(total_segments))

            use_compression = self.compress_enabled.get()
            digits = len(str(total_segments)) or 1
            results = []

            for segment_index in range(total_segments):
                start = segment_index * segment_size
                end = min(start + segment_size, len(self.pdf_files))
                current_files = self.pdf_files[start:end]
                if not current_files:
                    continue

                output_name = f"{base_name}_{segment_index + 1:0{digits}d}.pdf"
                self.root.after(
                    0,
                    lambda idx=segment_index + 1,
                           total=total_segments,
                           files=list(current_files),
                           name=output_name:
                        self._update_segment_merge_progress(idx, total, files, name)
                )

                result = self._merge_single_segment(
                    output_dir,
                    base_name,
                    segment_index + 1,
                    digits,
                    current_files,
                    use_compression
                )

                if result is None:
                    return

                results.append(result)

            self.root.after(0, lambda: self._segment_merge_complete(results, output_dir))

        except Exception as e:
            self.root.after(0, lambda err=str(e): self._merge_error(err))

    def _merge_normal_mode(self, output_file):
        """普通模式合并PDF"""
        # 检查是否启用压缩
        use_compression = self.compress_enabled.get()

        # 统计原始文件总大小（避免除零）
        original_total_size = sum(Path(f).stat().st_size for f in self.pdf_files) or 1

        # 创建PDF写入器
        pdf_writer = PdfWriter()

        # 逐个读取并添加PDF文件
        total_pages = 0
        for i, pdf_file in enumerate(self.pdf_files, 1):
            file_name = Path(pdf_file).name
            is_valid, reason = self._validate_pdf_file(pdf_file)
            if not is_valid:
                self.root.after(0, lambda msg=reason, name=file_name: self._merge_error(msg, name, context_index=i))
                return

            # 在主线程中更新进度
            status_text = f"压缩合并: {file_name}" if use_compression else file_name
            self.root.after(0, lambda f=status_text, idx=i, total=len(self.pdf_files):
                           self._update_merge_progress(f, idx, total))

            try:
                with open(pdf_file, 'rb') as file:
                    pdf_reader = PdfReader(file, strict=False)
                    file_pages = len(pdf_reader.pages)

                    # 添加所有页面
                    for page_num in range(file_pages):
                        page = pdf_reader.pages[page_num]
                        pdf_writer.add_page(page)
                        total_pages += 1

            except Exception as e:
                # 在主线程中显示错误
                self.root.after(0, lambda err=str(e), name=file_name:
                               self._merge_error(err, name))
                return

        # 在主线程中更新保存状态
        self.root.after(0, lambda: self._update_saving_status())

        if use_compression:
            use_compression = self._apply_compression(pdf_writer, mode="normal")

        try:
            with open(output_file, 'wb') as output:
                if use_compression:
                    pdf_writer.add_metadata({'/Producer': 'PDF Master - Compressed'})
                else:
                    pdf_writer.add_metadata({'/Producer': 'PDF Master - Normal Merge'})
                pdf_writer.write(output)
        except Exception as e:
            if self._is_empty_file(output_file):
                with suppress(Exception):
                    Path(output_file).unlink()
            raise

        # 在主线程中完成合并
        output_name = Path(output_file).name
        output_size = Path(output_file).stat().st_size
        file_size = output_size / 1024
        size_str = f"{file_size:.1f} KB" if file_size < 1024 else f"{file_size/1024:.2f} MB"
        size_ratio = output_size / original_total_size if original_total_size else None

        self.root.after(0, lambda: self._merge_complete(output_file, output_name, total_pages, size_str, size_ratio))
    
    def _init_merge_ui(self):
        """初始化合并UI状态（在主线程中调用）"""
        self.is_merging = True
        self.merge_button.config(state=tk.DISABLED)
        if hasattr(self, 'segment_merge_button'):
            self.segment_merge_button.config(state=tk.DISABLED)
        self.show_progress(True)
        self.progress_bar['maximum'] = len(self.pdf_files) + 1
        self.update_status("🔄 正在合并PDF文件...", "info")
        self.update_progress(0, "准备开始合并...")
        self.compression_warning_shown = False
    
    def _update_merge_progress(self, file_name, current, total):
        """更新合并进度（在主线程中调用）"""
        # 截断过长的文件名以避免显示不完整
        display_name = self._truncate_filename(file_name, max_length=50)
        self.update_progress(current, f"正在处理第 {current}/{total} 个文件: {display_name}")
        self.update_status(f"🔄 处理中: {display_name} ({current}/{total})", "info")
    
    def _truncate_filename(self, filename, max_length=50):
        """截断过长的文件名"""
        if len(filename) <= max_length:
            return filename
        # 保留前部分和扩展名
        name_part = filename[:max_length-10]
        ext_part = filename[-7:]  # 包括扩展名
        return f"{name_part}...{ext_part}"
    
    def _update_saving_status(self):
        """更新保存状态（在主线程中调用）"""
        self.update_progress(len(self.pdf_files) + 0.5, "正在保存文件...")
        self.update_status("💾 正在保存文件...", "info")
    
    def _merge_complete(self, output_file, output_name, total_pages, size_str, size_ratio=None):
        """合并完成（在主线程中调用）"""
        self.update_progress(len(self.pdf_files) + 1, "合并完成！")
        self.show_progress(False)
        
        # 构建消息
        message = (f"PDF文件合并成功！\n\n"
                  f"📁 文件: {output_name}\n"
                  f"📄 合并了 {len(self.pdf_files)} 个文件\n"
                  f"📑 共 {total_pages} 页\n"
                  f"💾 文件大小: {size_str}\n")
        
        if size_ratio is not None:
            message += f"📊 大小比例: {size_ratio:.2f}x（相对原始文件总大小）\n"
            if size_ratio > 3:
                message += "⚠️ 提示: 输出文件超过原始大小的3倍，可考虑关闭压缩或拆分处理\n"
        
        message += f"\n保存位置: {output_file}"
        
        messagebox.showinfo("✅ 合并成功", message)
        
        self.update_status(f"✅ 合并完成：{output_name} ({total_pages} 页)", "success")
        self.is_merging = False
        self.merge_button.config(state=tk.NORMAL)
        if hasattr(self, 'segment_merge_button'):
            self.segment_merge_button.config(state=tk.NORMAL)
            
    def _init_segment_merge_ui(self, total_segments):
        """初始化分段合并UI状态（主线程调用）"""
        self.is_merging = True
        self.merge_button.config(state=tk.DISABLED)
        if hasattr(self, 'segment_merge_button'):
            self.segment_merge_button.config(state=tk.DISABLED)
        self.show_progress(True)
        maximum = max(total_segments, 1) + 1
        self.progress_bar['maximum'] = maximum
        self.update_status("📦 正在分段合并PDF文件...", "info")
        self.update_progress(0, "准备开始分段合并...")
        self.compression_warning_shown = False

    def _update_segment_merge_progress(self, current, total, files, output_name):
        """更新分段合并进度显示（主线程调用）"""
        preview_names = [
            self._truncate_filename(Path(file_path).name, max_length=25)
            for file_path in files[:3]
        ]

        preview_text = ", ".join(preview_names)
        if len(files) > 3:
            preview_text += f" 等 {len(files)} 个文件"
        elif not preview_text:
            preview_text = ""

        status_text = f"正在生成第 {current}/{total} 个文件: {self._truncate_filename(output_name, 40)}"
        if preview_text:
            status_text += f"\n包含: {preview_text}"

        self.update_progress(current, status_text)
        self.update_status(f"📦 分段合并进行中 ({current}/{total})", "info")

    def _merge_single_segment(self, output_dir, base_name, index, digits, files, use_compression):
        """合并单个分段，返回结果信息"""
        pdf_writer = PdfWriter()
        total_pages = 0

        for pdf_file in files:
            file_name = Path(pdf_file).name
            is_valid, reason = self._validate_pdf_file(pdf_file)
            if not is_valid:
                segment_number = f"{index:0{digits}d}"
                self.root.after(0, lambda msg=reason, name=file_name:
                               self._merge_error(msg, name, segment_index=segment_number))
                return None
            try:
                with open(pdf_file, 'rb') as file:
                    pdf_reader = PdfReader(file, strict=False)
                    for page in pdf_reader.pages:
                        pdf_writer.add_page(page)
                        total_pages += 1
            except Exception as e:
                self.root.after(0, lambda err=str(e), name=file_name: self._merge_error(err, name))
                return None

        output_path = self._generate_segment_output_path(output_dir, base_name, index, digits)

        if use_compression and pdf_writer.pages:
            use_compression = self._apply_compression(pdf_writer, mode="segment")

        try:
            with open(output_path, 'wb') as output_file:
                if use_compression:
                    pdf_writer.add_metadata({'/Producer': 'PDF Master - Segmented Merge (Compressed)'})
                else:
                    pdf_writer.add_metadata({'/Producer': 'PDF Master - Segmented Merge'})
                pdf_writer.write(output_file)
        except Exception as e:
            if self._is_empty_file(output_path):
                with suppress(Exception):
                    output_path.unlink()
            raise

        size_bytes = output_path.stat().st_size

        return {
            'path': output_path,
            'file_count': len(files),
            'pages': total_pages,
            'size': size_bytes
        }

    def _segment_merge_complete(self, results, output_dir):
        """分段合并完成（主线程调用）"""
        total_segments = len(results)
        self.update_progress(total_segments + 1, "分段合并完成！")
        self.show_progress(False)
        self.is_merging = False
        self.update_listbox()

        if not results:
            self.update_status("⚠️ 没有生成任何分段文件", "warning")
            messagebox.showwarning("提示", "未生成任何分段合并文件。")
            return

        message_lines = [
            "分段合并完成！",
            "",
            f"共生成 {total_segments} 个PDF文件："
        ]

        for idx, result in enumerate(results, 1):
            file_name = Path(result['path']).name
            size_str = self._format_size(result['size'])
            message_lines.append(
                f"{idx}. {file_name} — {result['file_count']} 个文件, {result['pages']} 页, {size_str}"
            )

        message_lines.extend([
            "",
            f"保存目录: {output_dir}"
        ])

        messagebox.showinfo("✅ 分段合并完成", "\n".join(message_lines))
        self.update_status(f"✅ 分段合并完成，共生成 {total_segments} 个文件", "success")

    def _generate_segment_output_path(self, output_dir, base_name, index, digits):
        """生成分段输出文件路径，避免重名"""
        base_filename = f"{base_name}_{index:0{digits}d}.pdf"
        output_path = output_dir / base_filename
        counter = 1

        while output_path.exists():
            base_filename = f"{base_name}_{index:0{digits}d}_{counter}.pdf"
            output_path = output_dir / base_filename
            counter += 1

        return output_path

    def _sanitize_filename(self, name, fallback="Merged"):
        """清理用户输入的文件名（去除非法字符）"""
        invalid_chars = '<>:"/\\|?*'
        sanitized = ''.join('_' if ch in invalid_chars else ch for ch in name)
        sanitized = sanitized.replace(' ', '_').strip().strip('.')
        return sanitized or fallback

    def _format_size(self, size_bytes):
        """格式化文件大小"""
        if size_bytes < 1024:
            return f"{size_bytes} B"

        size_kb = size_bytes / 1024
        if size_kb < 1024:
            return f"{size_kb:.1f} KB"

        size_mb = size_kb / 1024
        if size_mb < 1024:
            return f"{size_mb:.2f} MB"

        size_gb = size_mb / 1024
        return f"{size_gb:.2f} GB"

    def _apply_compression(self, pdf_writer, mode="normal"):
        """尝试压缩页面内容流，失败时自动回退"""
        errors = []
        for idx, page in enumerate(pdf_writer.pages, 1):
            try:
                page.compress_content_streams()
            except Exception as e:
                errors.append(f"第 {idx} 页: {e}")

        if errors:
            if not self.compression_warning_shown:
                self.compression_warning_shown = True

                def show_warning(msg):
                    messagebox.showwarning("压缩已关闭", msg)

                detail = "\n- ".join(errors[:5])
                message = (
                    "部分页面不支持压缩，已自动关闭压缩功能。\n\n"
                    "详情:\n- " + detail
                ) if detail else "压缩功能与该文件不兼容，已自动关闭。"
                if len(errors) > 5:
                    message += f"\n... 等 {len(errors)} 条"
                self.root.after(0, lambda msg=message: show_warning(msg))
            return False

        return True

    def _is_empty_file(self, filename):
        try:
            return Path(filename).exists() and Path(filename).stat().st_size == 0
        except Exception:
            return False

    def _validate_pdf_file(self, file_path):
        """检查文件是否为有效的PDF"""
        try:
            path = Path(file_path)
        except Exception:
            return False, "无法解析文件路径"

        if not path.exists():
            return False, "文件不存在"

        try:
            file_size = path.stat().st_size
        except Exception as e:
            return False, f"无法获取文件信息: {e}"

        if file_size == 0:
            return False, "文件为空"

        try:
            with open(path, 'rb') as f:
                header = f.read(1024)
        except Exception as e:
            return False, f"无法读取文件: {e}"

        if b"%PDF" not in header:
            return False, "文件不是有效的PDF格式"

        return True, ""

    def _merge_error(self, error_msg, file_name=None, context_index=None, segment_index=None):
        """显示合并错误（在主线程中调用）"""
        self.show_progress(False)
        self.is_merging = False
        self.merge_button.config(state=tk.NORMAL)
        if hasattr(self, 'segment_merge_button'):
            self.segment_merge_button.config(state=tk.NORMAL)
        
        if file_name:
            if context_index is not None:
                location = f"第 {context_index} 个文件"
            elif segment_index is not None:
                location = f"分段 {segment_index}"
            else:
                location = "当前文件"

            message_lines = [
                f"无法处理文件 ({location}): {file_name}",
                "",
                f"原因: {error_msg}",
                "",
                "请确认该文件是有效的PDF文档后再尝试。"
            ]
            message = "\n".join(message_lines)
            messagebox.showerror("错误", message)
        else:
            messagebox.showerror("❌ 错误", f"合并PDF文件时发生错误：\n{error_msg}")
        
        self.update_status(f"❌ 合并失败: {error_msg}", "error")


def main():
    """主函数"""
    root = tk.Tk()
    app = PDFMergerApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()


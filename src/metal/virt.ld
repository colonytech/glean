ENTRY(_start)
SECTIONS
{
  . = 0x40080000;
  .text : ALIGN(4096) { KEEP(*(.text.boot)) *(.text .text.*) }
  .rodata : ALIGN(16) { *(.rodata .rodata.*) }
  .data : ALIGN(16) { *(.data .data.*) }
  .bss (NOLOAD) : ALIGN(16) {
    __bss_begin = .;
    *(.bss .bss.* COMMON)
    . = ALIGN(16);
    __bss_end = .;
  }
  .stack (NOLOAD) : ALIGN(16) {
    __stack_bottom = .;
    . += stack_mib * 1024 * 1024;
    __stack_top = .;
  }
  /DISCARD/ : { *(.comment .note.* .eh_frame .eh_frame.*) }
}
ASSERT(__stack_top <= 0x40000000 + ram_mib * 1024 * 1024, "kernel and stack must fit virt RAM");

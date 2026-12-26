.section .text.boot,"ax",%progbits
.global _start
.type _start,%function
_start:
    msr daifset, #0xf
    ldr x1, =__stack_top
    mov sp, x1
    ldr x1, =__bss_begin
    ldr x2, =__bss_end
clear_bss:
    cmp x1, x2
    b.hs boot_stage
    str xzr, [x1], #8
    b clear_bss
boot_stage:
    mrs x0, CurrentEL
    cmp x0, #4
    b.ne call_stage
    mrs x1, CPACR_EL1
    orr x1, x1, #(3 << 20)
    msr CPACR_EL1, x1
    isb
call_stage:
    bl stage_main
    ldr w0, =0x84000008
    hvc #0
park:
    wfe
    b park
.size _start, .-_start

#ifndef PAYLOAD_PATH
#error a checked said payload is required
#endif
.section .rodata.payload,"a",%progbits
.balign 16
.global said_begin
.global said_end
said_begin:
    .incbin PAYLOAD_PATH
said_end:
    .byte 0

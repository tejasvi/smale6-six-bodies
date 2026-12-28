	.text
	.p2align 4
	.type	_ZL2ckRK2flPKiPKSt7complexIdES5_, @function
_ZL2ckRK2flPKiPKSt7complexIdES5_:
.LFB5442:
	.cfi_startproc
	leaq	8(%rsp), %r10
	.cfi_def_cfa 10, 0
	andq	$-32, %rsp
	vmovapd	%xmm0, %xmm10
	pushq	-8(%r10)
	pushq	%rbp
	movq	%rsp, %rbp
	.cfi_escape 0x10,0x6,0x2,0x76,0
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	.cfi_escape 0x10,0xf,0x2,0x76,0x78
	.cfi_escape 0x10,0xe,0x2,0x76,0x70
	.cfi_escape 0x10,0xd,0x2,0x76,0x68
	.cfi_escape 0x10,0xc,0x2,0x76,0x60
	movq	%rsi, %r12
	pushq	%r10
	.cfi_escape 0xf,0x3,0x76,0x58,0x6
	pushq	%rbx
	subq	$1280, %rsp
	.cfi_escape 0x10,0x3,0x2,0x76,0x50
	vmovsd	(%rdx), %xmm0
	movq	%fs:40, %rax
	movq	%rax, -56(%rbp)
	xorl	%eax, %eax
	vmovsd	%xmm0, -416(%rbp)
	vmovsd	8(%rdx), %xmm0
	vmovsd	%xmm0, -408(%rbp)
	vmovsd	16(%rdx), %xmm0
	vmovsd	%xmm0, -400(%rbp)
	vmovsd	24(%rdx), %xmm0
	vmovsd	%xmm0, -392(%rbp)
	vmovsd	32(%rdx), %xmm0
	vmovsd	%xmm0, -384(%rbp)
	vmovsd	40(%rdx), %xmm0
	vandpd	.LC2(%rip), %xmm10, %xmm2
	vmovsd	.LC3(%rip), %xmm3
	vmovsd	%xmm0, -376(%rbp)
	vxorpd	%xmm0, %xmm0, %xmm0
	vmovapd	%xmm0, -368(%rbp)
	vpxor	%xmm0, %xmm0, %xmm0
	vmovdqu	%ymm0, -352(%rbp)
	vmovdqu	%ymm0, -320(%rbp)
	vmovdqu	%ymm0, -288(%rbp)
	vmovdqu	%ymm0, -256(%rbp)
	vmovdqu	%ymm0, -224(%rbp)
	vmovdqu	%ymm0, -192(%rbp)
	vmovdqu	%ymm0, -160(%rbp)
	vmovdqu	%ymm0, -128(%rbp)
	vmovdqu	%ymm0, -96(%rbp)
	vandpd	.LC2(%rip), %xmm1, %xmm0
	vcomisd	%xmm0, %xmm2
	jbe	.L46
	vfmadd132sd	%xmm3, %xmm2, %xmm0
	vmovsd	%xmm0, -864(%rbp)
.L12:
	vmovsd	-416(%rbp), %xmm2
	vmovsd	-408(%rbp), %xmm9
	vandpd	.LC2(%rip), %xmm2, %xmm4
	vandpd	.LC2(%rip), %xmm9, %xmm0
	vcomisd	%xmm0, %xmm4
	ja	.L13
	vfmadd231sd	%xmm3, %xmm4, %xmm0
.L14:
	vmovsd	-400(%rbp), %xmm15
	vmovsd	-392(%rbp), %xmm14
	vmovsd	%xmm0, -816(%rbp)
	vandpd	.LC2(%rip), %xmm15, %xmm4
	vandpd	.LC2(%rip), %xmm14, %xmm0
	vcomisd	%xmm0, %xmm4
	ja	.L15
	vfmadd231sd	%xmm3, %xmm4, %xmm0
.L16:
	vmovsd	-384(%rbp), %xmm13
	vmovsd	-376(%rbp), %xmm12
	vmovsd	%xmm0, -808(%rbp)
	vandpd	.LC2(%rip), %xmm13, %xmm4
	vandpd	.LC2(%rip), %xmm12, %xmm0
	vcomisd	%xmm0, %xmm4
	ja	.L17
	vfmadd231sd	%xmm3, %xmm4, %xmm0
.L18:
	leaq	-784(%rbp), %rax
	vmovsd	%xmm3, -912(%rbp)
	vmovsd	.LC6(%rip), %xmm11
	vmovsd	-864(%rbp), %xmm3
	movq	%rax, -824(%rbp)
	leaq	-720(%rbp), %rax
	xorl	%edx, %edx
	leaq	-352(%rbp), %r10
	movq	%rax, -840(%rbp)
	leaq	-656(%rbp), %rax
	leaq	-256(%rbp), %r9
	movq	%rax, -848(%rbp)
	leaq	-592(%rbp), %rax
	leaq	-160(%rbp), %r8
	movq	%rax, -856(%rbp)
	leaq	-528(%rbp), %rax
	leaq	_ZL3PI6(%rip), %r15
	movq	%rax, -832(%rbp)
	leaq	_ZL3PJ6(%rip), %r14
	leaq	-464(%rbp), %r13
	movq	$0x000000000, -792(%rbp)
	vmovsd	%xmm0, -800(%rbp)
	vmovsd	%xmm2, -872(%rbp)
	vmovsd	%xmm9, -880(%rbp)
	vmovsd	%xmm15, -888(%rbp)
	vmovsd	%xmm14, -896(%rbp)
	vmovsd	%xmm13, -904(%rbp)
	.p2align 4
	.p2align 3
.L19:
	movslq	(%r15,%rdx), %rsi
	movslq	(%r14,%rdx), %rcx
	addq	$16, %r10
	addq	$16, %r9
	addq	$16, %r8
	movslq	(%r12,%rcx,4), %r11
	movslq	(%r12,%rsi,4), %rbx
	leaq	(%r11,%rbx,4), %rax
	leaq	(%rdi,%rbx,8), %rbx
	leaq	(%rdi,%r11,8), %r11
	vmovsd	64(%rbx), %xmm6
	vmovsd	96(%rbx), %xmm8
	vmovsd	1096(%rdi,%rax,8), %xmm0
	vmovsd	64(%r11), %xmm5
	salq	$4, %rax
	vmovsd	1224(%rbx), %xmm2
	vaddsd	%xmm8, %xmm6, %xmm13
	vmovsd	96(%r11), %xmm7
	addq	%rdi, %rax
	vmulsd	%xmm0, %xmm0, %xmm4
	movq	-824(%rbp), %rbx
	vaddsd	1224(%r11), %xmm2, %xmm2
	vmovsd	%xmm0, 0(%r13,%rdx,2)
	vaddsd	%xmm7, %xmm5, %xmm9
	vsubsd	%xmm2, %xmm0, %xmm14
	vmovsd	%xmm2, (%rbx,%rdx,2)
	vmulsd	%xmm2, %xmm2, %xmm15
	vaddsd	%xmm2, %xmm2, %xmm2
	movq	-840(%rbp), %rbx
	vmulsd	%xmm0, %xmm4, %xmm4
	vfmadd132sd	.LC5(%rip), %xmm2, %xmm0
	vmulsd	%xmm14, %xmm4, %xmm2
	vmulsd	%xmm15, %xmm0, %xmm0
	vdivsd	%xmm4, %xmm11, %xmm4
	vmulsd	%xmm14, %xmm2, %xmm2
	vdivsd	%xmm2, %xmm0, %xmm0
	vmovsd	-816(%rbp,%rcx,8), %xmm2
	salq	$4, %rcx
	vmulsd	%xmm13, %xmm2, %xmm13
	vmulsd	%xmm2, %xmm8, %xmm8
	vaddsd	%xmm3, %xmm4, %xmm4
	vmovsd	%xmm0, (%rbx,%rdx,2)
	movq	-848(%rbp), %rbx
	vmovsd	-816(%rbp,%rsi,8), %xmm0
	salq	$4, %rsi
	vfmadd132sd	%xmm0, %xmm13, %xmm9
	vfmadd132sd	%xmm0, %xmm8, %xmm7
	vmovsd	%xmm4, (%rbx,%rdx,2)
	movq	-856(%rbp), %rbx
	vmovsd	200(%rax), %xmm4
	vmovsd	208(%rax), %xmm0
	vmulsd	%xmm1, %xmm0, %xmm2
	vmovsd	%xmm9, (%rbx,%rdx,2)
	movq	-832(%rbp), %rbx
	vmovsd	%xmm7, (%rbx,%rdx,2)
	vmulsd	%xmm1, %xmm4, %xmm7
	addq	$4, %rdx
	vfmsub231sd	%xmm10, %xmm4, %xmm2
	vmovsd	592(%rax), %xmm4
	vfmadd132sd	%xmm10, %xmm7, %xmm0
	vsubsd	%xmm0, %xmm4, %xmm0
	vmovsd	584(%rax), %xmm4
	vsubsd	%xmm2, %xmm4, %xmm4
	vmovsd	%xmm0, -8(%r10)
	vmovapd	%xmm11, %xmm0
	vfmadd132sd	840(%rax), %xmm10, %xmm0
	vmovsd	%xmm4, -16(%r10)
	vmovsd	%xmm0, -16(%r9)
	vmovapd	%xmm11, %xmm0
	vfmadd132sd	848(%rax), %xmm1, %xmm0
	vmovsd	%xmm0, -8(%r9)
	vmulsd	-408(%rbp,%rsi), %xmm5, %xmm0
	vmulsd	-416(%rbp,%rsi), %xmm5, %xmm5
	vfnmadd231sd	-416(%rbp,%rcx), %xmm6, %xmm5
	vfnmadd132sd	-408(%rbp,%rcx), %xmm0, %xmm6
	vmovsd	%xmm5, -16(%r8)
	vmovsd	%xmm6, -8(%r8)
	cmpq	$24, %rdx
	jne	.L19
	vmovsd	-896(%rbp), %xmm14
	vmovsd	-328(%rbp), %xmm11
	vmovsd	-344(%rbp), %xmm4
	vmovsd	-888(%rbp), %xmm15
	vmulsd	%xmm11, %xmm12, %xmm0
	vmovsd	-904(%rbp), %xmm13
	vmovsd	-336(%rbp), %xmm6
	vmulsd	%xmm4, %xmm14, %xmm7
	vmovsd	-352(%rbp), %xmm10
	vmovsd	-880(%rbp), %xmm9
	vmovsd	%xmm4, -904(%rbp)
	vmovsd	-304(%rbp), %xmm1
	vmovsd	%xmm6, -896(%rbp)
	movslq	(%r12), %rsi
	vmulsd	%xmm4, %xmm9, %xmm4
	movslq	4(%r12), %rcx
	movslq	8(%r12), %rdx
	vmovsd	%xmm11, -880(%rbp)
	vmovsd	-872(%rbp), %xmm2
	leaq	(%rdi,%rsi,8), %r8
	movslq	12(%r12), %rax
	vmovsd	%xmm10, -888(%rbp)
	vfmsub231sd	%xmm6, %xmm13, %xmm0
	leaq	(%rdi,%rcx,8), %r9
	leaq	(%rdi,%rdx,8), %r11
	vmovsd	-912(%rbp), %xmm3
	vfnmadd231sd	%xmm10, %xmm15, %xmm7
	vmovsd	64(%r11), %xmm8
	leaq	(%rdi,%rax,8), %r10
	vfmsub231sd	%xmm10, %xmm2, %xmm4
	vsubsd	%xmm0, %xmm7, %xmm7
	vmovsd	-296(%rbp), %xmm0
	vmulsd	%xmm12, %xmm0, %xmm5
	vmulsd	%xmm14, %xmm0, %xmm0
	vmulsd	-280(%rbp), %xmm14, %xmm14
	vfmsub231sd	-288(%rbp), %xmm15, %xmm14
	vmulsd	-264(%rbp), %xmm12, %xmm12
	vfmsub231sd	-272(%rbp), %xmm13, %xmm12
	vfmsub231sd	%xmm13, %xmm1, %xmm5
	vfmsub231sd	%xmm15, %xmm1, %xmm0
	vmulsd	%xmm11, %xmm9, %xmm1
	vsubsd	%xmm5, %xmm4, %xmm4
	vxorpd	%xmm5, %xmm5, %xmm5
	vfmsub231sd	%xmm6, %xmm2, %xmm1
	vmovsd	-312(%rbp), %xmm6
	vmulsd	%xmm6, %xmm9, %xmm9
	vmovsd	%xmm6, -928(%rbp)
	vaddsd	%xmm1, %xmm0, %xmm0
	vmovsd	-320(%rbp), %xmm1
	vfmsub132sd	%xmm1, %xmm9, %xmm2
	vmovapd	%xmm7, %xmm9
	vmovsd	%xmm1, -920(%rbp)
	vmovsd	64(%r10), %xmm1
	vfmadd132sd	64(%r8), %xmm5, %xmm9
	vaddsd	%xmm2, %xmm14, %xmm14
	vmovsd	64(%r9), %xmm2
	vfmadd231sd	%xmm2, %xmm4, %xmm9
	vaddsd	%xmm12, %xmm14, %xmm6
	vfmadd231sd	%xmm8, %xmm0, %xmm9
	vfmadd231sd	%xmm6, %xmm1, %xmm9
	vandpd	.LC2(%rip), %xmm9, %xmm15
	vcomisd	%xmm5, %xmm15
	vmovsd	%xmm15, -912(%rbp)
	jbe	.L50
	vandpd	.LC2(%rip), %xmm7, %xmm7
	vfmadd132sd	96(%r8), %xmm5, %xmm7
	vmovsd	96(%r9), %xmm14
	vandpd	.LC2(%rip), %xmm4, %xmm4
	vmovsd	96(%r11), %xmm13
	vandpd	.LC2(%rip), %xmm0, %xmm0
	vmovsd	96(%r10), %xmm15
	vandpd	.LC2(%rip), %xmm6, %xmm6
	vfmadd132sd	%xmm14, %xmm7, %xmm4
	vfmadd132sd	%xmm13, %xmm4, %xmm0
	vfmadd132sd	%xmm15, %xmm0, %xmm6
	vmovsd	1224(%r8), %xmm0
	vcomisd	%xmm5, %xmm0
	vmovsd	%xmm6, -824(%rbp)
	ja	.L51
.L22:
	vmovsd	1224(%r9), %xmm0
	vxorpd	%xmm5, %xmm5, %xmm5
	vcomisd	%xmm5, %xmm0
	ja	.L52
.L24:
	vmovsd	1224(%r11), %xmm4
	vxorpd	%xmm0, %xmm0, %xmm0
	vcomisd	%xmm0, %xmm4
	ja	.L53
.L26:
	vmovsd	1224(%r10), %xmm0
	vxorpd	%xmm5, %xmm5, %xmm5
	vcomisd	%xmm5, %xmm0
	ja	.L54
.L28:
	vmovsd	%xmm3, -1320(%rbp)
	vmovapd	-592(%rbp), %ymm3
	salq	$2, %rsi
	vmovapd	%xmm2, %xmm9
	vmovapd	-688(%rbp), %xmm5
	vmovapd	-656(%rbp), %ymm7
	addq	%rsi, %rcx
	vmovsd	%xmm14, -1304(%rbp)
	vmovapd	%ymm3, -1168(%rbp)
	vmovapd	-720(%rbp), %ymm3
	vmovapd	-752(%rbp), %xmm12
	salq	$4, %rcx
	vmovapd	%xmm5, -1024(%rbp)
	vaddsd	%xmm2, %xmm14, %xmm5
	vmovapd	-528(%rbp), %ymm0
	vmovapd	-784(%rbp), %ymm6
	vmovapd	%ymm3, -1136(%rbp)
	addq	%rdi, %rcx
	addq	%rsi, %rdx
	vmovsd	-784(%rbp), %xmm3
	vmovapd	%ymm7, -1232(%rbp)
	addq	%rsi, %rax
	salq	$4, %rdx
	vmovapd	-560(%rbp), %xmm7
	vmovapd	%xmm12, -992(%rbp)
	addq	%rdi, %rdx
	salq	$4, %rax
	vmovapd	-496(%rbp), %xmm4
	vmovapd	-624(%rbp), %xmm10
	vmovsd	-656(%rbp), %xmm12
	vmovapd	%xmm7, -1008(%rbp)
	addq	%rdi, %rax
	vmovsd	-464(%rbp), %xmm7
	vmovsd	%xmm5, -872(%rbp)
	vmulsd	%xmm5, %xmm3, %xmm5
	vmovsd	%xmm3, -840(%rbp)
	vmovapd	%ymm0, -1200(%rbp)
	vmovapd	%xmm2, %xmm0
	vmovapd	%ymm6, -1072(%rbp)
	vmovapd	%xmm4, -1040(%rbp)
	vxorpd	%xmm4, %xmm4, %xmm4
	vfmadd132sd	200(%rcx), %xmm4, %xmm0
	vfmadd132sd	208(%rcx), %xmm4, %xmm9
	vmovapd	%xmm10, -976(%rbp)
	vfmadd231sd	%xmm14, %xmm7, %xmm5
	vmovsd	%xmm7, -1296(%rbp)
	vmovsd	%xmm12, -1096(%rbp)
	vmovsd	%xmm2, -1312(%rbp)
	vmovsd	-720(%rbp), %xmm2
	vmovsd	-776(%rbp), %xmm7
	vmovsd	-456(%rbp), %xmm6
	movq	%rdi, -1264(%rbp)
	vmovsd	%xmm2, -1088(%rbp)
	vaddsd	%xmm13, %xmm8, %xmm2
	vmovsd	-768(%rbp), %xmm10
	vmovsd	-712(%rbp), %xmm11
	vmovsd	%xmm6, -1280(%rbp)
	vaddsd	%xmm4, %xmm5, %xmm5
	vfmadd231sd	208(%rdx), %xmm8, %xmm9
	vmovsd	-648(%rbp), %xmm4
	vmovsd	%xmm11, -960(%rbp)
	vfmadd231sd	208(%rax), %xmm1, %xmm9
	vfmadd231sd	200(%rdx), %xmm8, %xmm0
	vmulsd	%xmm2, %xmm7, %xmm12
	vmovsd	%xmm15, -1104(%rbp)
	vfmadd231sd	200(%rax), %xmm1, %xmm0
	vmovsd	%xmm8, -1288(%rbp)
	vmovsd	-704(%rbp), %xmm8
	vmovsd	%xmm4, -1080(%rbp)
	vmovsd	%xmm7, -832(%rbp)
	vmulsd	%xmm9, %xmm9, %xmm9
	vmovsd	%xmm2, -856(%rbp)
	vfmadd231sd	%xmm6, %xmm13, %xmm12
	vaddsd	%xmm1, %xmm15, %xmm6
	vmovsd	%xmm13, -1272(%rbp)
	vmovsd	%xmm1, -1256(%rbp)
	vmovsd	%xmm10, -1248(%rbp)
	vmulsd	%xmm6, %xmm10, %xmm11
	vmovsd	%xmm6, -848(%rbp)
	vfmadd132sd	%xmm0, %xmm9, %xmm0
	vmovsd	%xmm8, -952(%rbp)
	vaddsd	%xmm5, %xmm12, %xmm12
	vmovsd	-448(%rbp), %xmm5
	vmovsd	%xmm5, -1240(%rbp)
	vfmadd231sd	%xmm5, %xmm15, %xmm11
	vaddsd	%xmm12, %xmm11, %xmm15
	vmovsd	%xmm15, -936(%rbp)
	vmovsd	-640(%rbp), %xmm15
	vmovsd	%xmm15, -944(%rbp)
	vzeroupper
	call	sqrt@PLT
	vsubsd	-936(%rbp), %xmm0, %xmm11
	vxorpd	%xmm4, %xmm4, %xmm4
	vcomisd	%xmm11, %xmm4
	jnb	.L30
	vmovapd	-1200(%rbp), %ymm0
	vmulpd	-1232(%rbp), %ymm0, %ymm0
	vmulpd	-1072(%rbp), %ymm0, %ymm0
	vmovapd	-1136(%rbp), %ymm1
	vmovapd	-976(%rbp), %xmm10
	vmovsd	-1312(%rbp), %xmm2
	vmovsd	-1296(%rbp), %xmm7
	vmovsd	-888(%rbp), %xmm13
	vmovsd	-1288(%rbp), %xmm8
	vmovsd	-1088(%rbp), %xmm14
	vfmadd132pd	-1168(%rbp), %ymm0, %ymm1
	vfmadd132sd	%xmm2, %xmm4, %xmm13
	vmovsd	-1280(%rbp), %xmm6
	vaddsd	%xmm4, %xmm1, %xmm12
	vunpckhpd	%xmm1, %xmm1, %xmm9
	vextractf128	$0x1, %ymm1, %xmm0
	vmovapd	-1008(%rbp), %xmm1
	vaddsd	%xmm12, %xmm9, %xmm9
	vaddsd	%xmm9, %xmm0, %xmm12
	vmulpd	-1040(%rbp), %xmm10, %xmm9
	vunpckhpd	%xmm0, %xmm0, %xmm0
	vmovsd	.LC8(%rip), %xmm10
	vmulpd	-992(%rbp), %xmm9, %xmm9
	vfmadd132pd	-1024(%rbp), %xmm9, %xmm1
	vaddsd	%xmm0, %xmm12, %xmm0
	vaddsd	%xmm1, %xmm0, %xmm12
	vmovsd	-904(%rbp), %xmm0
	vunpckhpd	%xmm1, %xmm1, %xmm9
	vmovsd	-864(%rbp), %xmm1
	vfmadd132sd	%xmm2, %xmm4, %xmm0
	vmulsd	%xmm7, %xmm7, %xmm2
	vaddsd	%xmm12, %xmm9, %xmm9
	vmovsd	-1096(%rbp), %xmm12
	vfmadd132sd	-840(%rbp), %xmm14, %xmm12
	vmovsd	-896(%rbp), %xmm14
	vfmadd231sd	-880(%rbp), %xmm8, %xmm0
	vmulsd	-872(%rbp), %xmm12, %xmm12
	vfmadd132sd	%xmm8, %xmm13, %xmm14
	vmovsd	-1272(%rbp), %xmm13
	vmulsd	%xmm6, %xmm6, %xmm8
	vdivsd	%xmm2, %xmm10, %xmm2
	vdivsd	%xmm8, %xmm10, %xmm8
	vfmadd231sd	%xmm1, %xmm7, %xmm2
	vfmadd132sd	-1304(%rbp), %xmm12, %xmm2
	vmovapd	%xmm1, %xmm12
	vaddsd	%xmm4, %xmm2, %xmm2
	vmovsd	-1080(%rbp), %xmm4
	vfmadd231sd	%xmm1, %xmm6, %xmm8
	vmovsd	-960(%rbp), %xmm1
	vfmadd132sd	-832(%rbp), %xmm1, %xmm4
	vmulsd	-856(%rbp), %xmm4, %xmm4
	vmovsd	-1256(%rbp), %xmm1
	vfmadd231sd	-920(%rbp), %xmm1, %xmm14
	vfmadd132sd	-928(%rbp), %xmm0, %xmm1
	vmovsd	-1240(%rbp), %xmm5
	vmovsd	-1104(%rbp), %xmm15
	vandpd	.LC2(%rip), %xmm1, %xmm1
	movq	-1264(%rbp), %rdi
	vmulsd	%xmm5, %xmm5, %xmm0
	vmovsd	-1320(%rbp), %xmm3
	vfmadd231sd	%xmm8, %xmm13, %xmm4
	vdivsd	%xmm0, %xmm10, %xmm0
	vmovsd	-1248(%rbp), %xmm10
	vaddsd	%xmm2, %xmm4, %xmm4
	vmovsd	-944(%rbp), %xmm2
	vfmadd213sd	-952(%rbp), %xmm10, %xmm2
	vmulsd	-848(%rbp), %xmm2, %xmm2
	vfmadd231sd	%xmm12, %xmm5, %xmm0
	vfmadd231sd	%xmm0, %xmm15, %xmm2
	vandpd	.LC2(%rip), %xmm14, %xmm0
	vcomisd	%xmm1, %xmm0
	vaddsd	%xmm4, %xmm2, %xmm2
	ja	.L55
	vfmadd132sd	%xmm3, %xmm1, %xmm0
.L33:
	movslq	(%r12), %rdx
	movslq	4(%r12), %rax
	vaddsd	%xmm0, %xmm2, %xmm0
	vmovsd	-152(%rbp), %xmm2
	vmovsd	-160(%rbp), %xmm8
	vmulsd	-576(%rbp), %xmm10, %xmm10
	salq	$2, %rdx
	vfmadd132sd	-512(%rbp), %xmm10, %xmm5
	leaq	(%rax,%rdx), %rcx
	salq	$2, %rax
	salq	$4, %rcx
	addq	%rdi, %rcx
	vmovsd	200(%rcx), %xmm1
	vmovsd	208(%rcx), %xmm4
	movslq	8(%r12), %rcx
	vmulsd	%xmm1, %xmm2, %xmm12
	vmulsd	%xmm4, %xmm2, %xmm2
	leaq	(%rcx,%rdx), %rsi
	salq	$4, %rsi
	addq	%rdi, %rsi
	vmovsd	200(%rsi), %xmm13
	vfmsub231sd	%xmm1, %xmm8, %xmm2
	vfmadd132sd	%xmm4, %xmm12, %xmm8
	vxorpd	%xmm1, %xmm1, %xmm1
	vmovsd	-840(%rbp), %xmm4
	vmulsd	-592(%rbp), %xmm4, %xmm15
	vmovsd	208(%rsi), %xmm4
	vfmadd132sd	-528(%rbp), %xmm15, %xmm7
	vmovsd	-144(%rbp), %xmm12
	movslq	12(%r12), %rsi
	vaddsd	%xmm1, %xmm2, %xmm2
	vaddsd	%xmm1, %xmm8, %xmm8
	addq	%rsi, %rdx
	salq	$4, %rdx
	vaddsd	%xmm1, %xmm7, %xmm7
	vmovsd	-136(%rbp), %xmm1
	addq	%rdi, %rdx
	vmulsd	%xmm1, %xmm13, %xmm14
	vmulsd	%xmm1, %xmm4, %xmm1
	vfmadd132sd	%xmm12, %xmm14, %xmm4
	vfmsub231sd	%xmm12, %xmm13, %xmm1
	vmovsd	-120(%rbp), %xmm13
	vaddsd	%xmm8, %xmm4, %xmm4
	vmovsd	-128(%rbp), %xmm8
	vaddsd	%xmm1, %xmm2, %xmm1
	vmovsd	-832(%rbp), %xmm2
	vmulsd	-584(%rbp), %xmm2, %xmm2
	vfmadd132sd	-520(%rbp), %xmm2, %xmm6
	vmovsd	200(%rdx), %xmm2
	vmulsd	%xmm13, %xmm2, %xmm12
	vaddsd	%xmm7, %xmm6, %xmm6
	vmovsd	208(%rdx), %xmm7
	leaq	(%rcx,%rax), %rdx
	addq	%rsi, %rax
	salq	$4, %rdx
	salq	$4, %rax
	vmulsd	%xmm13, %xmm7, %xmm13
	addq	%rdi, %rdx
	addq	%rdi, %rax
	vaddsd	%xmm6, %xmm5, %xmm5
	vmovsd	-104(%rbp), %xmm6
	vfmsub132sd	%xmm8, %xmm13, %xmm2
	vaddsd	%xmm1, %xmm2, %xmm2
	vmovapd	%xmm7, %xmm1
	vmovsd	208(%rdx), %xmm7
	vfmadd132sd	%xmm8, %xmm12, %xmm1
	vmovsd	-112(%rbp), %xmm8
	vaddsd	%xmm4, %xmm1, %xmm1
	vmovsd	200(%rdx), %xmm4
	vmulsd	%xmm6, %xmm4, %xmm10
	vmulsd	%xmm6, %xmm7, %xmm6
	vfmadd132sd	%xmm8, %xmm10, %xmm7
	vfmsub132sd	%xmm8, %xmm6, %xmm4
	vmovsd	-440(%rbp), %xmm6
	vaddsd	%xmm1, %xmm7, %xmm7
	vmovsd	-760(%rbp), %xmm1
	vmulsd	-568(%rbp), %xmm1, %xmm1
	vfmadd231sd	-504(%rbp), %xmm6, %xmm1
	vmovsd	-96(%rbp), %xmm8
	vaddsd	%xmm2, %xmm4, %xmm4
	vmovsd	200(%rax), %xmm6
	vmovsd	208(%rax), %xmm2
	leaq	(%rsi,%rcx,4), %rax
	salq	$4, %rax
	addq	%rax, %rdi
	vaddsd	%xmm5, %xmm1, %xmm1
	vmovsd	-88(%rbp), %xmm5
	vmulsd	%xmm5, %xmm6, %xmm10
	vmulsd	%xmm5, %xmm2, %xmm5
	vfmadd132sd	%xmm8, %xmm10, %xmm2
	vfmsub132sd	%xmm8, %xmm5, %xmm6
	vmovsd	-752(%rbp), %xmm5
	vmovsd	208(%rdi), %xmm8
	vmulsd	-560(%rbp), %xmm5, %xmm5
	vaddsd	%xmm7, %xmm2, %xmm2
	vmovsd	-432(%rbp), %xmm7
	vfmadd231sd	-496(%rbp), %xmm7, %xmm5
	vmovsd	-72(%rbp), %xmm7
	vaddsd	%xmm4, %xmm6, %xmm6
	vmovsd	-80(%rbp), %xmm4
	vaddsd	%xmm1, %xmm5, %xmm5
	vmovsd	200(%rdi), %xmm1
	vmulsd	%xmm1, %xmm7, %xmm10
	vmulsd	%xmm8, %xmm7, %xmm7
	vfmsub132sd	%xmm4, %xmm7, %xmm1
	vfmadd132sd	%xmm8, %xmm10, %xmm4
	vmovsd	-488(%rbp), %xmm7
	vaddsd	%xmm2, %xmm4, %xmm4
	vmovsd	-552(%rbp), %xmm2
	vaddsd	%xmm6, %xmm1, %xmm1
	vmulsd	-744(%rbp), %xmm2, %xmm2
	vandpd	.LC2(%rip), %xmm1, %xmm1
	vandpd	.LC2(%rip), %xmm4, %xmm4
	vfmadd231sd	-424(%rbp), %xmm7, %xmm2
	vcomisd	%xmm4, %xmm1
	vaddsd	%xmm5, %xmm2, %xmm2
	jbe	.L48
	vfmadd231sd	%xmm3, %xmm4, %xmm1
.L36:
	vdivsd	%xmm11, %xmm0, %xmm0
	vaddsd	%xmm1, %xmm2, %xmm1
	vmovsd	-912(%rbp), %xmm3
	vsubsd	-824(%rbp), %xmm3, %xmm2
	vsubsd	%xmm9, %xmm2, %xmm2
	vfnmadd132sd	%xmm1, %xmm2, %xmm0
	vdivsd	%xmm3, %xmm0, %xmm0
	vzeroupper
.L9:
	movq	-56(%rbp), %rax
	subq	%fs:40, %rax
	jne	.L56
	addq	$1280, %rsp
	popq	%rbx
	popq	%r10
	.cfi_remember_state
	.cfi_def_cfa 10, 0
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	leaq	-8(%r10), %rsp
	.cfi_def_cfa 7, 8
	ret
	.p2align 4,,10
	.p2align 3
.L17:
	.cfi_restore_state
	vfmadd132sd	%xmm3, %xmm4, %xmm0
	jmp	.L18
	.p2align 4,,10
	.p2align 3
.L15:
	vfmadd132sd	%xmm3, %xmm4, %xmm0
	jmp	.L16
	.p2align 4,,10
	.p2align 3
.L13:
	vfmadd132sd	%xmm3, %xmm4, %xmm0
	jmp	.L14
	.p2align 4,,10
	.p2align 3
.L46:
	vfmadd132sd	%xmm3, %xmm0, %xmm2
	vmovsd	%xmm2, -864(%rbp)
	jmp	.L12
	.p2align 4,,10
	.p2align 3
.L55:
	vfmadd231sd	%xmm3, %xmm1, %xmm0
	jmp	.L33
	.p2align 4,,10
	.p2align 3
.L51:
	vmovsd	-248(%rbp), %xmm7
	vmovsd	-152(%rbp), %xmm6
	vmovsd	-256(%rbp), %xmm0
	vmovsd	-160(%rbp), %xmm4
	vmovsd	-232(%rbp), %xmm10
	vmulsd	%xmm0, %xmm6, %xmm9
	vmulsd	%xmm7, %xmm6, %xmm6
	vfmsub132sd	%xmm4, %xmm6, %xmm0
	vfmadd132sd	%xmm7, %xmm9, %xmm4
	vmovsd	-136(%rbp), %xmm6
	vmovsd	-144(%rbp), %xmm9
	vsubsd	%xmm0, %xmm5, %xmm0
	vsubsd	%xmm4, %xmm5, %xmm5
	vmovsd	-240(%rbp), %xmm4
	vmulsd	%xmm6, %xmm4, %xmm7
	vmulsd	%xmm6, %xmm10, %xmm6
	vfmadd231sd	%xmm9, %xmm10, %xmm7
	vmovsd	-128(%rbp), %xmm10
	vfmsub132sd	%xmm9, %xmm6, %xmm4
	vmovsd	-120(%rbp), %xmm6
	vmovsd	-216(%rbp), %xmm9
	vsubsd	%xmm4, %xmm0, %xmm11
	vmovsd	-224(%rbp), %xmm4
	vsubsd	%xmm7, %xmm5, %xmm0
	vmulsd	%xmm4, %xmm6, %xmm7
	vmulsd	%xmm9, %xmm6, %xmm6
	vfmadd231sd	%xmm9, %xmm10, %xmm7
	vfmsub132sd	%xmm10, %xmm6, %xmm4
	vsubsd	%xmm7, %xmm0, %xmm0
	vandpd	.LC2(%rip), %xmm0, %xmm0
	vmulsd	160(%r8), %xmm0, %xmm0
	vsubsd	%xmm4, %xmm11, %xmm4
	vandpd	.LC2(%rip), %xmm4, %xmm4
	vfmadd132sd	128(%r8), %xmm0, %xmm4
	vaddsd	-824(%rbp), %xmm4, %xmm7
	vmovsd	%xmm7, -824(%rbp)
	jmp	.L22
	.p2align 4,,10
	.p2align 3
.L52:
	vmovsd	-152(%rbp), %xmm7
	vmovsd	-160(%rbp), %xmm0
	vmovsd	-248(%rbp), %xmm6
	vmovsd	-256(%rbp), %xmm4
	vmovsd	-200(%rbp), %xmm10
	vmulsd	%xmm0, %xmm6, %xmm9
	vmulsd	%xmm7, %xmm6, %xmm6
	vfmsub132sd	%xmm4, %xmm6, %xmm0
	vfmadd132sd	%xmm7, %xmm9, %xmm4
	vmovsd	-104(%rbp), %xmm6
	vmovsd	-112(%rbp), %xmm9
	vaddsd	%xmm5, %xmm0, %xmm0
	vaddsd	%xmm5, %xmm4, %xmm4
	vmovsd	-208(%rbp), %xmm5
	vmulsd	%xmm6, %xmm5, %xmm7
	vmulsd	%xmm6, %xmm10, %xmm6
	vfmadd231sd	%xmm9, %xmm10, %xmm7
	vmovsd	-184(%rbp), %xmm10
	vfmsub132sd	%xmm9, %xmm6, %xmm5
	vmovsd	-88(%rbp), %xmm6
	vmovsd	-96(%rbp), %xmm9
	vsubsd	%xmm7, %xmm4, %xmm4
	vsubsd	%xmm5, %xmm0, %xmm0
	vmovsd	-192(%rbp), %xmm5
	vmulsd	%xmm6, %xmm5, %xmm7
	vmulsd	%xmm6, %xmm10, %xmm6
	vfmadd231sd	%xmm9, %xmm10, %xmm7
	vfmsub132sd	%xmm9, %xmm6, %xmm5
	vsubsd	%xmm7, %xmm4, %xmm4
	vandpd	.LC2(%rip), %xmm4, %xmm4
	vmulsd	160(%r9), %xmm4, %xmm4
	vsubsd	%xmm5, %xmm0, %xmm0
	vandpd	.LC2(%rip), %xmm0, %xmm0
	vfmadd132sd	128(%r9), %xmm4, %xmm0
	vaddsd	-824(%rbp), %xmm0, %xmm7
	vmovsd	%xmm7, -824(%rbp)
	jmp	.L24
	.p2align 4,,10
	.p2align 3
.L53:
	vmovsd	-136(%rbp), %xmm4
	vmovsd	-144(%rbp), %xmm6
	vmovsd	-232(%rbp), %xmm9
	vmovsd	-240(%rbp), %xmm5
	vmulsd	%xmm6, %xmm9, %xmm7
	vmulsd	%xmm4, %xmm9, %xmm9
	vfmsub132sd	%xmm5, %xmm9, %xmm6
	vfmadd132sd	%xmm4, %xmm7, %xmm5
	vmovsd	-104(%rbp), %xmm7
	vmovsd	-200(%rbp), %xmm4
	vmovsd	-112(%rbp), %xmm9
	vaddsd	%xmm0, %xmm6, %xmm6
	vaddsd	%xmm0, %xmm5, %xmm5
	vmovsd	-208(%rbp), %xmm0
	vmulsd	%xmm7, %xmm0, %xmm10
	vmulsd	%xmm7, %xmm4, %xmm7
	vfmadd132sd	%xmm9, %xmm10, %xmm4
	vmovsd	-168(%rbp), %xmm10
	vfmsub132sd	%xmm9, %xmm7, %xmm0
	vmovsd	-80(%rbp), %xmm9
	vaddsd	%xmm5, %xmm4, %xmm4
	vmovsd	-176(%rbp), %xmm5
	vaddsd	%xmm6, %xmm0, %xmm0
	vmovsd	-72(%rbp), %xmm6
	vmulsd	%xmm6, %xmm5, %xmm7
	vmulsd	%xmm6, %xmm10, %xmm6
	vfmadd231sd	%xmm9, %xmm10, %xmm7
	vfmsub132sd	%xmm9, %xmm6, %xmm5
	vsubsd	%xmm7, %xmm4, %xmm4
	vandpd	.LC2(%rip), %xmm4, %xmm4
	vmulsd	160(%r11), %xmm4, %xmm4
	vsubsd	%xmm5, %xmm0, %xmm0
	vandpd	.LC2(%rip), %xmm0, %xmm0
	vfmadd132sd	128(%r11), %xmm4, %xmm0
	vaddsd	-824(%rbp), %xmm0, %xmm7
	vmovsd	%xmm7, -824(%rbp)
	jmp	.L26
	.p2align 4,,10
	.p2align 3
.L54:
	vmovsd	-120(%rbp), %xmm6
	vmovsd	-128(%rbp), %xmm4
	vmovsd	-216(%rbp), %xmm9
	vmovsd	-224(%rbp), %xmm0
	vmovsd	-88(%rbp), %xmm10
	vmulsd	%xmm4, %xmm9, %xmm7
	vmulsd	%xmm6, %xmm9, %xmm9
	vfmsub132sd	%xmm0, %xmm9, %xmm4
	vfmadd132sd	%xmm6, %xmm7, %xmm0
	vmovsd	-96(%rbp), %xmm7
	vmovsd	-192(%rbp), %xmm6
	vmulsd	%xmm10, %xmm6, %xmm9
	vaddsd	%xmm5, %xmm4, %xmm4
	vaddsd	%xmm5, %xmm0, %xmm0
	vmovsd	-184(%rbp), %xmm5
	vmulsd	%xmm10, %xmm5, %xmm10
	vfmadd132sd	%xmm7, %xmm9, %xmm5
	vmovsd	-80(%rbp), %xmm9
	vfmsub132sd	%xmm7, %xmm10, %xmm6
	vaddsd	%xmm0, %xmm5, %xmm5
	vmovsd	-72(%rbp), %xmm7
	vmovsd	-176(%rbp), %xmm0
	vmulsd	%xmm7, %xmm0, %xmm10
	vaddsd	%xmm4, %xmm6, %xmm6
	vmovsd	-168(%rbp), %xmm4
	vmulsd	%xmm7, %xmm4, %xmm7
	vfmadd132sd	%xmm9, %xmm10, %xmm4
	vfmsub132sd	%xmm9, %xmm7, %xmm0
	vaddsd	%xmm5, %xmm4, %xmm4
	vandpd	.LC2(%rip), %xmm4, %xmm4
	vmulsd	160(%r10), %xmm4, %xmm4
	vaddsd	%xmm6, %xmm0, %xmm0
	vandpd	.LC2(%rip), %xmm0, %xmm0
	vfmadd132sd	128(%r10), %xmm4, %xmm0
	vaddsd	-824(%rbp), %xmm0, %xmm7
	vmovsd	%xmm7, -824(%rbp)
	jmp	.L28
	.p2align 4,,10
	.p2align 3
.L50:
	vzeroupper
.L30:
	vmovsd	.LC1(%rip), %xmm0
	jmp	.L9
	.p2align 4,,10
	.p2align 3
.L48:
	vfmadd132sd	%xmm3, %xmm4, %xmm1
	jmp	.L36
.L56:
	call	__stack_chk_fail@PLT
	.cfi_endproc
.LFE5442:
	.size	_ZL2ckRK2flPKiPKSt7complexIdES5_, .-_ZL2ckRK2flPKiPKSt7complexIdES5_
	.p2align 4
	.type	_ZL4fsetR2fliiPKdS2_, @function
_ZL4fsetR2fliiPKdS2_:
.LFB5431:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	pushq	%r15
	.cfi_offset 15, -24
	movq	%rcx, %r15
	pushq	%r14
	pushq	%r13
	.cfi_offset 14, -32
	.cfi_offset 13, -40
	movq	%r8, %r13
	pushq	%r12
	pushq	%r10
	pushq	%rbx
	.cfi_offset 12, -48
	.cfi_offset 10, -56
	.cfi_offset 3, -64
	movq	%rdi, %rbx
	subq	$80, %rsp
	movl	%esi, -84(%rbp)
	testl	%edx, %edx
	je	.L81
	xorl	%eax, %eax
	cmpl	$2, %edx
	movl	$1, %ecx
	setne	%al
	addl	$2, %eax
.L58:
	addl	$1, %edx
	vxorpd	%xmm0, %xmm0, %xmm0
	movl	%ecx, 192(%rbx)
	xorl	%r12d, %r12d
	movslq	%edx, %rdx
	movl	%eax, 196(%rbx)
	cltq
	vxorpd	%xmm1, %xmm1, %xmm1
	vmovupd	%ymm0, 128(%rbx)
	salq	$4, %rdx
	vmovupd	%ymm0, 160(%rbx)
	vxorpd	%xmm0, %xmm0, %xmm0
	vmovupd	%xmm0, (%rbx)
	vmovq	.LC12(%rip), %xmm0
	vmovupd	%xmm0, (%rbx,%rdx)
	movslq	%ecx, %rdx
	vmovupd	24(%r15), %xmm0
	movq	%rdx, %rcx
	salq	$4, %rcx
	vmovupd	%xmm0, (%rbx,%rcx)
	movq	%rax, %rcx
	vmovupd	40(%r15), %xmm0
	salq	$4, %rcx
	vmovupd	%xmm0, (%rbx,%rcx)
	vmovsd	24(%r13), %xmm0
	vmovsd	%xmm0, 128(%rbx,%rdx,8)
	vmovsd	32(%r13), %xmm0
	vmovsd	%xmm0, 160(%rbx,%rdx,8)
	vmovsd	40(%r13), %xmm0
	vmovsd	%xmm0, 128(%rbx,%rax,8)
	vmovsd	48(%r13), %xmm0
	vmovsd	%xmm0, 160(%rbx,%rax,8)
	movq	$0x000000000, 1256(%rbx)
	vzeroupper
	cmpq	$3, %r12
	je	.L97
.L59:
	vmovsd	(%r15,%r12,8), %xmm0
	vmovsd	%xmm0, 64(%rbx,%r12,8)
	vaddsd	%xmm1, %xmm0, %xmm0
	vmovsd	0(%r13,%r12,8), %xmm2
	vmovsd	%xmm2, 96(%rbx,%r12,8)
	vmovsd	%xmm0, 1256(%rbx)
	vmovsd	160(%rbx,%r12,8), %xmm1
	vmovsd	128(%rbx,%r12,8), %xmm0
	vmulsd	%xmm1, %xmm1, %xmm1
	vfmadd132sd	%xmm0, %xmm1, %xmm0
	call	sqrt@PLT
	vmovsd	%xmm0, 1224(%rbx,%r12,8)
	addq	$1, %r12
	vmovsd	1256(%rbx), %xmm1
	cmpq	$3, %r12
	jne	.L59
.L97:
	movq	.LC8(%rip), %rax
	movq	%rbx, %r12
	movq	%rbx, %r14
	xorl	%r15d, %r15d
	vaddsd	.LC8(%rip), %xmm1, %xmm1
	vmovsd	152(%rbx), %xmm0
	movq	$0x000000000, 120(%rbx)
	movq	%rax, 88(%rbx)
	vmovsd	%xmm1, 1256(%rbx)
	vmovsd	184(%rbx), %xmm1
	vmulsd	%xmm1, %xmm1, %xmm1
	vfmadd132sd	%xmm0, %xmm1, %xmm0
	call	sqrt@PLT
	movq	%rbx, -120(%rbp)
	movq	$0x000000000, 456(%rbx)
	movq	$0x000000000, 464(%rbx)
	movq	$0x000000000, 472(%rbx)
	movq	$0x000000000, 480(%rbx)
	movq	$0x000000000, 488(%rbx)
	movq	$0x000000000, 496(%rbx)
	movq	$0x000000000, 504(%rbx)
	movq	$0x000000000, 512(%rbx)
	vmovsd	%xmm0, 1248(%rbx)
	vxorpd	%xmm0, %xmm0, %xmm0
	vmovupd	%xmm0, 520(%rbx)
	vmovupd	%xmm0, 536(%rbx)
	vmovupd	%xmm0, 552(%rbx)
	vmovupd	%xmm0, 568(%rbx)
.L60:
	testq	%r15, %r15
	je	.L68
.L95:
	movq	-120(%rbp), %rdi
	movl	%r15d, %r13d
	movl	%r15d, %r9d
	xorl	%esi, %esi
	xorl	%edx, %edx
.L78:
	cmpl	%edx, %r9d
	je	.L69
	vmovupd	(%r14), %xmm1
	vsubpd	(%rbx,%rsi,2), %xmm1, %xmm1
	movq	%rsi, -56(%rbp)
	movl	%edx, -92(%rbp)
	movl	%r9d, -88(%rbp)
	vunpckhpd	%xmm1, %xmm1, %xmm2
	vmovupd	%xmm1, 200(%rdi)
	vmulsd	%xmm2, %xmm2, %xmm2
	movq	%rdi, -80(%rbp)
	vmovapd	%xmm1, -112(%rbp)
	vfmadd231sd	%xmm1, %xmm1, %xmm2
	vmovapd	%xmm2, %xmm0
	vmovsd	%xmm2, -64(%rbp)
	call	sqrt@PLT
	movq	-56(%rbp), %rsi
	vmovapd	%xmm0, %xmm3
	vmovsd	%xmm0, 1096(%r12,%rsi)
	vmovsd	1224(%rbx,%rsi), %xmm0
	vaddsd	1224(%rbx,%r15,8), %xmm0, %xmm0
	vcomisd	%xmm3, %xmm0
	jnb	.L65
	vmovapd	-112(%rbp), %xmm1
	vxorpd	%xmm4, %xmm4, %xmm4
	vmovddup	-64(%rbp), %xmm0
	movl	-88(%rbp), %r9d
	movl	-92(%rbp), %edx
	vpermilpd	$1, %xmm1, %xmm3
	vmovapd	%xmm1, %xmm6
	movq	-80(%rbp), %rdi
	vfmaddsub132pd	%xmm4, %xmm3, %xmm6
	vfmsubadd132pd	%xmm4, %xmm1, %xmm3
	cmpl	%edx, %r9d
	vdivpd	%xmm0, %xmm3, %xmm2
	vdivpd	%xmm0, %xmm6, %xmm6
	vunpckhpd	%xmm2, %xmm2, %xmm3
	vmovapd	%xmm2, %xmm0
	vmulsd	%xmm3, %xmm2, %xmm5
	vmulsd	%xmm3, %xmm3, %xmm3
	vaddsd	%xmm5, %xmm5, %xmm5
	vfmsub132sd	%xmm2, %xmm3, %xmm0
	vmovddup	%xmm5, %xmm7
	vmovddup	%xmm0, %xmm3
	vunpcklpd	%xmm5, %xmm0, %xmm0
	jge	.L98
	movl	-84(%rbp), %eax
	movl	$4, %ecx
	subl	%edx, %ecx
	cmpq	$1, %r15
	sarx	%ecx, %eax, %ecx
	cmovne	%eax, %ecx
	andl	$1, %ecx
.L75:
	vmovsd	.LC8(%rip), %xmm5
	testl	%ecx, %ecx
	je	.L72
	vxorpd	.LC13(%rip), %xmm0, %xmm0
	vmovsd	.LC11(%rip), %xmm5
.L72:
	vmulpd	%xmm7, %xmm6, %xmm7
	vmovddup	%xmm5, %xmm5
	vmovupd	%xmm0, 584(%rdi)
	vunpckhpd	%xmm0, %xmm0, %xmm0
	vfmaddsub132pd	%xmm2, %xmm7, %xmm3
	vmulpd	%xmm5, %xmm3, %xmm3
	vmovupd	%xmm3, 840(%rdi)
	vmovsd	64(%rbx,%rsi), %xmm2
	vmulsd	%xmm2, %xmm0, %xmm0
	vmovddup	%xmm2, %xmm3
	vfmadd213pd	456(%r14), %xmm3, %xmm1
	vmovupd	%xmm1, 456(%r14)
	vmulsd	584(%rdi), %xmm2, %xmm1
	vunpcklpd	%xmm0, %xmm1, %xmm0
	vaddpd	520(%r14), %xmm0, %xmm0
	vmovupd	%xmm0, 520(%r14)
.L69:
	addl	$1, %edx
	addq	$16, %rdi
	addq	$8, %rsi
	cmpl	$4, %edx
	jne	.L78
	addq	$1, %r15
	cmpq	$4, %r15
	jne	.L99
	movl	$1, %eax
.L57:
	addq	$80, %rsp
	popq	%rbx
	popq	%r10
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	.cfi_remember_state
	.cfi_def_cfa 7, 8
	ret
	.p2align 4,,10
	.p2align 3
.L68:
	.cfi_restore_state
	movq	-120(%rbp), %rax
	movl	$8, %r15d
	movl	$1, %r13d
	leaq	16(%rax), %rdx
.L62:
	vmovupd	(%r14), %xmm1
	vsubpd	(%rbx,%r15,2), %xmm1, %xmm1
	movq	%rdx, -64(%rbp)
	vunpckhpd	%xmm1, %xmm1, %xmm2
	vmovupd	%xmm1, 200(%rdx)
	vmulsd	%xmm2, %xmm2, %xmm2
	vmovapd	%xmm1, -80(%rbp)
	vfmadd231sd	%xmm1, %xmm1, %xmm2
	vmovapd	%xmm2, %xmm0
	vmovsd	%xmm2, -56(%rbp)
	call	sqrt@PLT
	movq	-64(%rbp), %rdx
	vmovapd	-80(%rbp), %xmm1
	vmovsd	%xmm0, 1096(%r12,%r15)
	vmovapd	%xmm0, %xmm3
	vmovsd	1224(%rbx), %xmm0
	vaddsd	1224(%rbx,%r15), %xmm0, %xmm0
	vcomisd	%xmm3, %xmm0
	jnb	.L65
	vxorpd	%xmm2, %xmm2, %xmm2
	vmovddup	-56(%rbp), %xmm0
	vxorpd	%xmm4, %xmm4, %xmm4
	movl	-84(%rbp), %eax
	vpermilpd	$1, %xmm1, %xmm3
	movl	$6, %esi
	vfmsubadd132pd	%xmm3, %xmm1, %xmm2
	vfmaddsub132pd	%xmm1, %xmm3, %xmm4
	subl	%r13d, %esi
	btl	%esi, %eax
	vdivpd	%xmm0, %xmm2, %xmm2
	vdivpd	%xmm0, %xmm4, %xmm4
	vunpckhpd	%xmm2, %xmm2, %xmm3
	vmovapd	%xmm2, %xmm0
	vmulsd	%xmm3, %xmm2, %xmm5
	vmulsd	%xmm3, %xmm3, %xmm3
	vaddsd	%xmm5, %xmm5, %xmm5
	vfmsub132sd	%xmm2, %xmm3, %xmm0
	vmovddup	%xmm5, %xmm6
	vmovddup	%xmm0, %xmm3
	vunpcklpd	%xmm5, %xmm0, %xmm0
	vmovsd	.LC8(%rip), %xmm5
	jnc	.L63
	vxorpd	.LC13(%rip), %xmm0, %xmm0
	vmovsd	.LC11(%rip), %xmm5
.L63:
	vmulpd	%xmm6, %xmm4, %xmm4
	vmovddup	%xmm5, %xmm5
	addl	$1, %r13d
	addq	$16, %rdx
	vmovupd	%xmm0, 568(%rdx)
	vunpckhpd	%xmm0, %xmm0, %xmm0
	vfmaddsub132pd	%xmm3, %xmm4, %xmm2
	vmulpd	%xmm5, %xmm2, %xmm2
	vmovupd	%xmm2, 824(%rdx)
	vmovsd	64(%rbx,%r15), %xmm2
	addq	$8, %r15
	vmulsd	%xmm2, %xmm0, %xmm0
	vmovddup	%xmm2, %xmm3
	vfmadd213pd	456(%r14), %xmm3, %xmm1
	vmovupd	%xmm1, 456(%r14)
	vmulsd	568(%rdx), %xmm2, %xmm1
	vunpcklpd	%xmm0, %xmm1, %xmm0
	vaddpd	520(%r14), %xmm0, %xmm0
	vmovupd	%xmm0, 520(%r14)
	cmpl	$4, %r13d
	jne	.L62
	addq	$64, -120(%rbp)
	addq	$16, %r14
	addq	$32, %r12
	movl	$1, %r15d
	jmp	.L95
	.p2align 4,,10
	.p2align 3
.L98:
	testl	%edx, %edx
	jne	.L100
	movl	$6, %ecx
	subl	%r13d, %ecx
	sarx	%ecx, -84(%rbp), %ecx
.L76:
	notl	%ecx
	andl	$1, %ecx
	jmp	.L75
	.p2align 4,,10
	.p2align 3
.L100:
	movl	-84(%rbp), %eax
	movl	$4, %ecx
	subl	%r13d, %ecx
	cmpl	$1, %edx
	sarx	%ecx, %eax, %ecx
	cmovne	%eax, %ecx
	jmp	.L76
	.p2align 4,,10
	.p2align 3
.L99:
	addq	$64, -120(%rbp)
	addq	$16, %r14
	addq	$32, %r12
	jmp	.L60
	.p2align 4,,10
	.p2align 3
.L81:
	movl	$2, %ecx
	movl	$3, %eax
	jmp	.L58
	.p2align 4,,10
	.p2align 3
.L65:
	xorl	%eax, %eax
	jmp	.L57
	.cfi_endproc
.LFE5431:
	.size	_ZL4fsetR2fliiPKdS2_, .-_ZL4fsetR2fliiPKdS2_
	.p2align 4
	.globl	nx_refused
	.type	nx_refused, @function
nx_refused:
.LFB5445:
	.cfi_startproc
	endbr64
	movq	_ZL3NXF(%rip), %rax
	ret
	.cfi_endproc
.LFE5445:
	.size	nx_refused, .-nx_refused
	.p2align 4
	.globl	nx_mg
	.type	nx_mg, @function
nx_mg:
.LFB5446:
	.cfi_startproc
	endbr64
	leaq	8(%rsp), %r10
	.cfi_def_cfa 10, 0
	andq	$-32, %rsp
	vpxor	%xmm0, %xmm0, %xmm0
	movl	%edi, %r9d
	pushq	-8(%r10)
	pushq	%rbp
	movq	%rsp, %rbp
	.cfi_escape 0x10,0x6,0x2,0x76,0
	pushq	%r15
	pushq	%r14
	leaq	-1128(%rbp), %rdi
	pushq	%r13
	pushq	%r12
	pushq	%r10
	.cfi_escape 0xf,0x3,0x76,0x58,0x6
	.cfi_escape 0x10,0xf,0x2,0x76,0x78
	.cfi_escape 0x10,0xe,0x2,0x76,0x70
	.cfi_escape 0x10,0xd,0x2,0x76,0x68
	.cfi_escape 0x10,0xc,0x2,0x76,0x60
	pushq	%rbx
	subq	$1472, %rsp
	.cfi_escape 0x10,0x3,0x2,0x76,0x50
	movq	%r8, -1520(%rbp)
	movq	%rcx, %r8
	movl	$32, %ecx
	movq	%fs:40, %rax
	movq	%rax, -56(%rbp)
	xorl	%eax, %eax
	vmovdqa	%ymm0, -1328(%rbp)
	vmovdqa	%ymm0, -1296(%rbp)
	vmovdqu	%ymm0, -872(%rbp)
	vmovdqu	%ymm0, -840(%rbp)
	vmovdqu	%ymm0, -808(%rbp)
	vmovdqu	%ymm0, -776(%rbp)
	rep stosq
	leaq	-744(%rbp), %rdi
	movl	$32, %ecx
	rep stosq
	leaq	-488(%rbp), %rdi
	movl	$32, %ecx
	rep stosq
	leaq	-1328(%rbp), %rax
	movq	%rdx, %rcx
	movl	%esi, %edx
	movl	$0, -1136(%rbp)
	movl	%r9d, %esi
	movq	%rax, %rdi
	movq	%rax, -1496(%rbp)
	movl	$0, -1132(%rbp)
	movq	$0x000000000, -72(%rbp)
	vzeroupper
	call	_ZL4fsetR2fliiPKdS2_
	movl	%eax, -1460(%rbp)
	testl	%eax, %eax
	je	.L228
	movl	%eax, %edx
	xorl	%r15d, %r15d
	movl	$3, %esi
	movl	$2, %r9d
	movq	-1136(%rbp), %rax
	leaq	_ZL3ORD(%rip), %rbx
	vmovq	%rax, %xmm2
	movq	%rax, -1416(%rbp)
	vpextrd	$1, %xmm2, -1464(%rbp)
	vmovsd	-72(%rbp), %xmm2
	vmovsd	%xmm2, -1408(%rbp)
	vmovsd	.LC1(%rip), %xmm2
	vmovsd	%xmm2, -1424(%rbp)
	.p2align 4
	.p2align 3
.L170:
	leal	(%r15,%r15), %r13d
	xorl	%r12d, %r12d
	xorl	%r14d, %r14d
.L225:
	movslq	%edx, %rax
	vxorpd	%xmm2, %xmm2, %xmm2
	vpxor	%xmm7, %xmm7, %xmm7
	leaq	28(%rax), %rcx
	vmovdqa	%ymm7, -1392(%rbp)
	vpxor	%xmm7, %xmm7, %xmm7
	salq	$4, %rcx
	vmovdqa	%xmm7, -1360(%rbp)
	leaq	-1328(%rbp,%rcx), %rcx
	vmovsd	8(%rcx), %xmm0
	vmovsd	16(%rcx), %xmm1
	vucomisd	%xmm2, %xmm0
	jp	.L171
	jne	.L171
	vucomisd	%xmm2, %xmm1
	jp	.L171
	je	.L222
.L171:
	leaq	32(%rax), %rcx
	vmulsd	%xmm1, %xmm1, %xmm4
	vmovsd	.LC20(%rip), %xmm7
	salq	$4, %rcx
	leaq	-1328(%rbp,%rcx), %rcx
	vmovsd	16(%rcx), %xmm2
	vmovsd	8(%rcx), %xmm5
	vmulsd	%xmm1, %xmm2, %xmm3
	vfmadd231sd	%xmm0, %xmm0, %xmm4
	vfmadd231sd	%xmm5, %xmm0, %xmm3
	vdivsd	%xmm4, %xmm3, %xmm3
	vandpd	.LC2(%rip), %xmm3, %xmm6
	vcomisd	%xmm6, %xmm7
	jbe	.L222
	vmulsd	%xmm1, %xmm5, %xmm5
	vfmsub132sd	%xmm0, %xmm5, %xmm2
	vdivsd	%xmm4, %xmm2, %xmm2
	vandpd	.LC2(%rip), %xmm2, %xmm4
	vcomisd	%xmm4, %xmm7
	jbe	.L222
	vmulsd	.LC21(%rip), %xmm3, %xmm3
	vmovsd	.LC22(%rip), %xmm4
	vmulsd	.LC21(%rip), %xmm2, %xmm2
	vroundsd	$12, %xmm3, %xmm3, %xmm3
	vmulsd	%xmm4, %xmm3, %xmm6
	vroundsd	$12, %xmm2, %xmm2, %xmm2
	vmulsd	%xmm4, %xmm2, %xmm2
	vmovsd	%xmm6, -1400(%rbp)
	testl	%r12d, %r12d
	jne	.L229
	movl	-1464(%rbp), %r8d
	movl	-1416(%rbp), %ecx
.L177:
	movslq	%r8d, %r11
	vmovsd	-1264(%rbp,%r11,8), %xmm4
	cmpl	%edx, %r8d
	je	.L280
	leaq	52(%r11,%rax,4), %rdi
	vaddsd	%xmm4, %xmm4, %xmm8
	salq	$4, %rdi
	leaq	-1328(%rbp,%rdi), %rdi
	vmulsd	16(%rdi), %xmm8, %xmm9
	vmulsd	8(%rdi), %xmm8, %xmm8
	vfmadd231sd	-1400(%rbp), %xmm4, %xmm8
	vfmadd231sd	%xmm4, %xmm2, %xmm9
.L183:
	cmpl	%r9d, %r8d
	je	.L281
	movslq	%r9d, %rdi
	vaddsd	%xmm4, %xmm4, %xmm3
	leaq	52(%r11,%rdi,4), %r10
	salq	$4, %r10
	leaq	-1328(%rbp,%r10), %r10
	vmulsd	16(%r10), %xmm3, %xmm11
	vmulsd	8(%r10), %xmm3, %xmm3
	vfmadd231sd	-1400(%rbp), %xmm4, %xmm3
	vfmadd231sd	%xmm4, %xmm2, %xmm11
	vmovsd	%xmm3, -1456(%rbp)
	cmpl	%esi, %r8d
	je	.L282
.L190:
	movslq	%esi, %r10
	vaddsd	%xmm4, %xmm4, %xmm5
	leaq	52(%r11,%r10,4), %r8
	salq	$4, %r8
	leaq	-1328(%rbp,%r8), %r8
	vmulsd	16(%r8), %xmm5, %xmm6
	vmulsd	8(%r8), %xmm5, %xmm5
	vfmadd231sd	-1400(%rbp), %xmm4, %xmm5
	vfmadd132sd	%xmm2, %xmm6, %xmm4
.L195:
	leaq	28(%r10), %r8
	vmovsd	-1456(%rbp), %xmm3
	salq	$4, %r8
	leaq	-1328(%rbp,%r8), %r8
	vmovsd	8(%r8), %xmm7
	vmovsd	16(%r8), %xmm10
	leaq	28(%rdi), %r8
	salq	$4, %r8
	vmulsd	%xmm11, %xmm7, %xmm14
	leaq	-1328(%rbp,%r8), %r8
	vmulsd	%xmm11, %xmm10, %xmm15
	vmovsd	16(%r8), %xmm12
	vmovsd	8(%r8), %xmm13
	movslq	%ecx, %r8
	vmulsd	%xmm4, %xmm13, %xmm6
	vfmadd231sd	%xmm3, %xmm10, %xmm14
	vfmsub231sd	%xmm3, %xmm7, %xmm15
	vfmadd231sd	%xmm5, %xmm12, %xmm6
	vmovapd	%xmm14, %xmm3
	vmulsd	%xmm4, %xmm12, %xmm14
	vsubsd	%xmm3, %xmm6, %xmm6
	vmulsd	%xmm1, %xmm4, %xmm3
	vfmsub231sd	%xmm5, %xmm13, %xmm14
	vsubsd	%xmm15, %xmm14, %xmm15
	vmulsd	%xmm1, %xmm5, %xmm14
	vfmsub132sd	%xmm0, %xmm3, %xmm5
	vmulsd	%xmm9, %xmm10, %xmm3
	vfmadd132sd	%xmm0, %xmm14, %xmm4
	vmulsd	%xmm9, %xmm7, %xmm14
	vfmsub132sd	%xmm8, %xmm3, %xmm7
	vmovsd	-1456(%rbp), %xmm3
	vfmadd132sd	%xmm8, %xmm14, %xmm10
	vsubsd	%xmm5, %xmm7, %xmm7
	vmulsd	%xmm3, %xmm1, %xmm5
	vmulsd	%xmm1, %xmm11, %xmm1
	vsubsd	%xmm4, %xmm10, %xmm10
	vmulsd	%xmm9, %xmm13, %xmm4
	vmulsd	%xmm9, %xmm12, %xmm9
	vfmsub132sd	%xmm0, %xmm1, %xmm3
	vfmadd132sd	%xmm11, %xmm5, %xmm0
	vfmadd231sd	%xmm8, %xmm12, %xmm4
	vmovsd	-1264(%rbp,%r8,8), %xmm12
	vfmsub231sd	%xmm8, %xmm13, %xmm9
	vsubsd	%xmm4, %xmm0, %xmm4
	vsubsd	%xmm9, %xmm3, %xmm3
	cmpl	%esi, %ecx
	je	.L283
	leaq	52(%r8,%r10,4), %rsi
	vaddsd	%xmm12, %xmm12, %xmm1
	salq	$4, %rsi
	leaq	-1328(%rbp,%rsi), %rsi
	vmulsd	16(%rsi), %xmm1, %xmm9
	vmulsd	8(%rsi), %xmm1, %xmm1
	vfmadd231sd	-1400(%rbp), %xmm12, %xmm1
	vfmadd231sd	%xmm12, %xmm2, %xmm9
.L201:
	vmulsd	%xmm1, %xmm4, %xmm0
	vmulsd	%xmm9, %xmm4, %xmm5
	vfmadd132sd	%xmm3, %xmm0, %xmm9
	vfmsub132sd	%xmm3, %xmm5, %xmm1
	cmpl	%r9d, %ecx
	je	.L284
	leaq	52(%r8,%rdi,4), %rsi
	vaddsd	%xmm12, %xmm12, %xmm5
	salq	$4, %rsi
	leaq	-1328(%rbp,%rsi), %rsi
	vmulsd	16(%rsi), %xmm5, %xmm11
	vmulsd	8(%rsi), %xmm5, %xmm5
	vfmadd231sd	-1400(%rbp), %xmm12, %xmm5
	vfmadd231sd	%xmm12, %xmm2, %xmm11
.L207:
	vmulsd	%xmm5, %xmm10, %xmm0
	vmulsd	%xmm11, %xmm10, %xmm8
	vfmadd132sd	%xmm7, %xmm0, %xmm11
	vfmsub132sd	%xmm7, %xmm8, %xmm5
	cmpl	%edx, %ecx
	je	.L285
	leaq	52(%r8,%rax,4), %rax
	vaddsd	%xmm12, %xmm12, %xmm8
	salq	$4, %rax
	leaq	-1328(%rbp,%rax), %rax
	vmulsd	16(%rax), %xmm8, %xmm0
	vmulsd	8(%rax), %xmm8, %xmm8
	vfmadd231sd	-1400(%rbp), %xmm12, %xmm8
	vfmadd231sd	%xmm12, %xmm2, %xmm0
.L213:
	vmulsd	%xmm0, %xmm6, %xmm13
	vmulsd	%xmm8, %xmm6, %xmm12
	vfmsub132sd	%xmm15, %xmm13, %xmm8
	vfmadd132sd	%xmm15, %xmm12, %xmm0
	vaddsd	%xmm8, %xmm5, %xmm5
	vaddsd	%xmm11, %xmm0, %xmm0
	vaddsd	%xmm1, %xmm5, %xmm5
	vxorpd	%xmm1, %xmm1, %xmm1
	vaddsd	%xmm9, %xmm0, %xmm0
	vucomisd	%xmm1, %xmm5
	jp	.L214
	jne	.L214
	vucomisd	%xmm1, %xmm0
	jp	.L214
	je	.L222
.L214:
	vunpcklpd	%xmm7, %xmm10, %xmm1
	vunpcklpd	%xmm15, %xmm6, %xmm8
	vunpcklpd	%xmm10, %xmm7, %xmm7
	vinsertf128	$0x1, %xmm1, %ymm8, %ymm8
	vunpcklpd	%xmm6, %xmm15, %xmm1
	vinsertf128	$0x1, %xmm7, %ymm1, %ymm1
	vxorpd	.LC7(%rip), %xmm0, %xmm7
	testl	%r14d, %r14d
	je	.L217
	vxorpd	%xmm9, %xmm9, %xmm9
	vmovapd	%xmm0, %xmm7
	vfnmsub132sd	%xmm9, %xmm5, %xmm7
	vfmsub132sd	%xmm9, %xmm0, %xmm5
.L217:
	vbroadcastsd	%xmm7, %ymm0
	vbroadcastsd	%xmm5, %ymm9
	vmovsd	%xmm3, -1512(%rbp)
	vmulpd	%ymm8, %ymm0, %ymm0
	vmovsd	%xmm4, -1504(%rbp)
	vmovsd	%xmm2, -1488(%rbp)
	vmovsd	%xmm5, -1480(%rbp)
	vmovsd	%xmm7, -1472(%rbp)
	vfmaddsub132pd	%ymm1, %ymm0, %ymm9
	vxorpd	%xmm1, %xmm1, %xmm1
	vmulsd	%xmm6, %xmm5, %xmm0
	vmulsd	%xmm7, %xmm6, %xmm6
	vmovapd	%ymm9, -1456(%rbp)
	vfmadd231sd	%xmm7, %xmm15, %xmm0
	vfmsub231sd	%xmm15, %xmm5, %xmm6
	vandpd	.LC2(%rip), %xmm0, %xmm0
	vandpd	.LC2(%rip), %xmm6, %xmm6
	vaddsd	%xmm6, %xmm0, %xmm0
	vzeroupper
	call	fmax@PLT
	vmovapd	-1456(%rbp), %ymm9
	vmovapd	%xmm0, %xmm1
	vextractf128	$0x1, %ymm9, %xmm6
	vunpckhpd	%xmm6, %xmm6, %xmm8
	vandpd	.LC2(%rip), %xmm6, %xmm6
	vandpd	.LC2(%rip), %xmm8, %xmm8
	vaddsd	%xmm6, %xmm8, %xmm0
	vzeroupper
	call	fmax@PLT
	vmovsd	-1480(%rbp), %xmm5
	vmovsd	-1472(%rbp), %xmm7
	vmovsd	-1504(%rbp), %xmm4
	vmovapd	%xmm0, %xmm1
	vmovsd	-1512(%rbp), %xmm3
	vmulsd	%xmm4, %xmm5, %xmm0
	vmulsd	%xmm7, %xmm4, %xmm4
	vfmsub231sd	%xmm3, %xmm5, %xmm4
	vfmadd132sd	%xmm7, %xmm0, %xmm3
	vandpd	.LC2(%rip), %xmm3, %xmm5
	vandpd	.LC2(%rip), %xmm4, %xmm0
	vaddsd	%xmm0, %xmm5, %xmm0
	vmovsd	%xmm3, -1480(%rbp)
	vmovsd	%xmm4, -1472(%rbp)
	call	fmax@PLT
	vmovapd	%xmm0, %xmm1
	vxorpd	%xmm0, %xmm0, %xmm0
	vcomisd	%xmm0, %xmm1
	jbe	.L222
	vmovsd	.LC24(%rip), %xmm0
	vcomisd	%xmm1, %xmm0
	jbe	.L222
	vmovsd	.LC25(%rip), %xmm0
	movq	-1416(%rbp), %rax
	leaq	-1392(%rbp), %rdx
	movq	%rbx, %rsi
	vmovsd	-1408(%rbp), %xmm6
	movq	-1496(%rbp), %rdi
	vdivsd	%xmm1, %xmm0, %xmm0
	movq	%rax, -1136(%rbp)
	vmovsd	%xmm6, -72(%rbp)
	vbroadcastsd	%xmm0, %ymm1
	vmulpd	-1456(%rbp), %ymm1, %ymm1
	vroundpd	$12, %ymm1, %ymm1
	vmovapd	%ymm1, -1392(%rbp)
	vmulsd	-1480(%rbp), %xmm0, %xmm1
	vmulsd	-1472(%rbp), %xmm0, %xmm0
	vroundsd	$12, %xmm1, %xmm1, %xmm1
	vmovsd	%xmm1, -1352(%rbp)
	vmovsd	-1488(%rbp), %xmm1
	vroundsd	$12, %xmm0, %xmm0, %xmm0
	vmovsd	%xmm0, -1360(%rbp)
	vmovsd	-1400(%rbp), %xmm0
	vzeroupper
	call	_ZL2ckRK2flPKiPKSt7complexIdES5_
	vcomisd	-1424(%rbp), %xmm0
	jbe	.L222
	movq	-1520(%rbp), %rdx
	leal	(%r14,%r13), %eax
	vmovsd	%xmm0, -1424(%rbp)
	movl	%eax, (%rdx)
	.p2align 4
	.p2align 3
.L222:
	cmpl	$1, %r14d
	jne	.L223
	cmpl	$1, %r12d
	je	.L224
	movl	(%rbx), %edx
	movl	4(%rbx), %r9d
	addl	$2, %r13d
	xorl	%r14d, %r14d
	movl	8(%rbx), %esi
	movl	-1460(%rbp), %r12d
	jmp	.L225
	.p2align 4,,10
	.p2align 3
.L223:
	movl	(%rbx), %edx
	movl	4(%rbx), %r9d
	movl	8(%rbx), %esi
	movl	-1460(%rbp), %r14d
	jmp	.L225
	.p2align 4,,10
	.p2align 3
.L224:
	addl	$2, %r15d
	cmpl	$24, %r15d
	je	.L278
	addq	$16, %rbx
	movl	(%rbx), %edx
	movl	4(%rbx), %r9d
	movl	8(%rbx), %esi
	jmp	.L170
	.p2align 4,,10
	.p2align 3
.L229:
	movl	-1416(%rbp), %r8d
	movl	-1464(%rbp), %ecx
	jmp	.L177
	.p2align 4,,10
	.p2align 3
.L281:
	testl	%r8d, %r8d
	je	.L185
	leaq	13(%r11), %rdi
	vmovsd	-1264(%rbp), %xmm5
	vxorpd	%xmm6, %xmm6, %xmm6
	salq	$6, %rdi
	leaq	-1328(%rbp,%rdi), %rdi
	vmovapd	%xmm5, %xmm3
	vfmadd132sd	16(%rdi), %xmm6, %xmm5
	vfmadd132sd	8(%rdi), %xmm6, %xmm3
	cmpl	$1, %r8d
	je	.L286
	movq	%r11, %rdi
	vmovsd	-1256(%rbp), %xmm6
	salq	$6, %rdi
	leaq	-48(%rbp,%rdi), %rdi
	vfmadd231sd	-424(%rdi), %xmm6, %xmm3
	vfmadd231sd	-416(%rdi), %xmm6, %xmm5
	cmpl	$2, %r8d
	je	.L187
	vmovsd	-1248(%rbp), %xmm6
	vfmadd231sd	-408(%rdi), %xmm6, %xmm3
	vfmadd231sd	-400(%rdi), %xmm6, %xmm5
	cmpl	$3, %r8d
	jne	.L187
.L188:
	vmovsd	-1408(%rbp), %xmm6
	movslq	%r9d, %rdi
	vsubsd	%xmm4, %xmm6, %xmm11
	vmovsd	.LC23(%rip), %xmm6
	vmulsd	%xmm6, %xmm3, %xmm3
	vfnmadd231sd	-1400(%rbp), %xmm11, %xmm3
	vmulsd	%xmm6, %xmm5, %xmm5
	vmovsd	%xmm3, -1456(%rbp)
	vfnmadd132sd	%xmm2, %xmm5, %xmm11
	cmpl	%esi, %r8d
	jne	.L190
.L282:
	testl	%esi, %esi
	je	.L191
	leaq	13(%r11), %r8
	vmovsd	-1264(%rbp), %xmm6
	vxorpd	%xmm7, %xmm7, %xmm7
	salq	$6, %r8
	leaq	-1328(%rbp,%r8), %r8
	vmovapd	%xmm6, %xmm5
	vfmadd132sd	16(%r8), %xmm7, %xmm6
	vfmadd132sd	8(%r8), %xmm7, %xmm5
	cmpl	$1, %esi
	je	.L287
	movq	%r11, %r8
	vmovsd	-1256(%rbp), %xmm7
	salq	$6, %r8
	leaq	-48(%rbp,%r8), %r8
	vfmadd231sd	-424(%r8), %xmm7, %xmm5
	vfmadd231sd	-416(%r8), %xmm7, %xmm6
	cmpl	$2, %esi
	je	.L193
	vmovsd	-1248(%rbp), %xmm7
	vfmadd231sd	-408(%r8), %xmm7, %xmm5
	vfmadd231sd	-400(%r8), %xmm7, %xmm6
	cmpl	$3, %esi
	jne	.L193
.L194:
	vmovsd	-1408(%rbp), %xmm7
	movslq	%esi, %r10
	vsubsd	%xmm4, %xmm7, %xmm4
	vmovsd	.LC23(%rip), %xmm7
	vmulsd	%xmm7, %xmm6, %xmm6
	vmulsd	%xmm7, %xmm5, %xmm5
	vfnmadd231sd	-1400(%rbp), %xmm4, %xmm5
	vfnmadd132sd	%xmm2, %xmm6, %xmm4
	jmp	.L195
	.p2align 4,,10
	.p2align 3
.L280:
	testl	%r8d, %r8d
	je	.L288
	leaq	13(%r11), %rdi
	vmovsd	-1264(%rbp), %xmm3
	vxorpd	%xmm5, %xmm5, %xmm5
	salq	$6, %rdi
	leaq	-1328(%rbp,%rdi), %rdi
	vmovapd	%xmm3, %xmm8
	vfmadd132sd	16(%rdi), %xmm5, %xmm3
	vfmadd132sd	8(%rdi), %xmm5, %xmm8
	cmpl	$1, %r8d
	je	.L289
	movq	%r11, %rdi
	vmovsd	-1256(%rbp), %xmm5
	salq	$6, %rdi
	leaq	-48(%rbp,%rdi), %rdi
	vfmadd231sd	-424(%rdi), %xmm5, %xmm8
	vfmadd231sd	-416(%rdi), %xmm5, %xmm3
	cmpl	$2, %r8d
	je	.L180
	vmovsd	-1248(%rbp), %xmm5
	vfmadd231sd	-408(%rdi), %xmm5, %xmm8
	vfmadd231sd	-400(%rdi), %xmm5, %xmm3
	cmpl	$3, %r8d
	jne	.L180
.L182:
	vmovsd	.LC23(%rip), %xmm5
	vmovsd	-1408(%rbp), %xmm6
	vmulsd	%xmm5, %xmm3, %xmm3
	vsubsd	%xmm4, %xmm6, %xmm9
	vmulsd	%xmm5, %xmm8, %xmm8
	vfnmadd231sd	-1400(%rbp), %xmm9, %xmm8
	vfnmadd132sd	%xmm2, %xmm3, %xmm9
	jmp	.L183
	.p2align 4,,10
	.p2align 3
.L285:
	testl	%ecx, %ecx
	je	.L209
	leaq	13(%r8), %rax
	vmovsd	-1264(%rbp), %xmm0
	vxorpd	%xmm13, %xmm13, %xmm13
	salq	$6, %rax
	leaq	-1328(%rbp,%rax), %rax
	vmovapd	%xmm0, %xmm8
	vfmadd132sd	16(%rax), %xmm13, %xmm0
	vfmadd132sd	8(%rax), %xmm13, %xmm8
	cmpl	$1, %ecx
	je	.L290
	movq	%r8, %rax
	vmovsd	-1256(%rbp), %xmm13
	salq	$6, %rax
	leaq	-48(%rbp,%rax), %rax
	vfmadd231sd	-424(%rax), %xmm13, %xmm8
	vfmadd231sd	-416(%rax), %xmm13, %xmm0
	cmpl	$2, %ecx
	je	.L211
	vmovsd	-1248(%rbp), %xmm13
	vfmadd231sd	-408(%rax), %xmm13, %xmm8
	vfmadd231sd	-400(%rax), %xmm13, %xmm0
	cmpl	$3, %ecx
	jne	.L211
.L212:
	vmovsd	-1408(%rbp), %xmm13
	vsubsd	%xmm12, %xmm13, %xmm12
	vmovsd	.LC23(%rip), %xmm13
	vmulsd	%xmm13, %xmm0, %xmm0
	vmulsd	%xmm13, %xmm8, %xmm8
	vfnmadd231sd	-1400(%rbp), %xmm12, %xmm8
	vfnmadd231sd	%xmm12, %xmm2, %xmm0
	jmp	.L213
	.p2align 4,,10
	.p2align 3
.L283:
	testl	%ecx, %ecx
	je	.L197
	leaq	13(%r10), %rsi
	vmovsd	-1264(%rbp), %xmm0
	vxorpd	%xmm5, %xmm5, %xmm5
	salq	$6, %rsi
	leaq	-1328(%rbp,%rsi), %rsi
	vmovapd	%xmm0, %xmm1
	vfmadd132sd	16(%rsi), %xmm5, %xmm0
	vfmadd132sd	8(%rsi), %xmm5, %xmm1
	cmpl	$1, %ecx
	je	.L291
	salq	$6, %r10
	vmovsd	-1256(%rbp), %xmm5
	leaq	-48(%rbp,%r10), %r10
	vfmadd231sd	-424(%r10), %xmm5, %xmm1
	vfmadd231sd	-416(%r10), %xmm5, %xmm0
	cmpl	$2, %ecx
	je	.L199
	vmovsd	-1248(%rbp), %xmm5
	vfmadd231sd	-408(%r10), %xmm5, %xmm1
	vfmadd231sd	-400(%r10), %xmm5, %xmm0
	cmpl	$3, %ecx
	jne	.L199
.L200:
	vmovsd	-1408(%rbp), %xmm5
	vsubsd	%xmm12, %xmm5, %xmm9
	vmovsd	.LC23(%rip), %xmm5
	vmulsd	%xmm5, %xmm0, %xmm0
	vmulsd	%xmm5, %xmm1, %xmm1
	vfnmadd231sd	-1400(%rbp), %xmm9, %xmm1
	vfnmadd132sd	%xmm2, %xmm0, %xmm9
	jmp	.L201
	.p2align 4,,10
	.p2align 3
.L284:
	testl	%ecx, %ecx
	je	.L203
	leaq	13(%r8), %rsi
	vmovsd	-1264(%rbp), %xmm0
	vxorpd	%xmm8, %xmm8, %xmm8
	salq	$6, %rsi
	leaq	-1328(%rbp,%rsi), %rsi
	vmovapd	%xmm0, %xmm5
	vfmadd132sd	16(%rsi), %xmm8, %xmm0
	vfmadd132sd	8(%rsi), %xmm8, %xmm5
	cmpl	$1, %ecx
	je	.L292
	movq	%r8, %rsi
	vmovsd	-1256(%rbp), %xmm8
	salq	$6, %rsi
	leaq	-48(%rbp,%rsi), %rsi
	vfmadd231sd	-424(%rsi), %xmm8, %xmm5
	vfmadd231sd	-416(%rsi), %xmm8, %xmm0
	cmpl	$2, %ecx
	je	.L205
	vmovsd	-1248(%rbp), %xmm8
	vfmadd231sd	-408(%rsi), %xmm8, %xmm5
	vfmadd231sd	-400(%rsi), %xmm8, %xmm0
	cmpl	$3, %ecx
	jne	.L205
.L206:
	vmovsd	.LC23(%rip), %xmm8
	vmovsd	-1408(%rbp), %xmm13
	vmulsd	%xmm8, %xmm0, %xmm0
	vsubsd	%xmm12, %xmm13, %xmm11
	vmulsd	%xmm8, %xmm5, %xmm5
	vfnmadd231sd	-1400(%rbp), %xmm11, %xmm5
	vfnmadd132sd	%xmm2, %xmm0, %xmm11
	jmp	.L207
	.p2align 4,,10
	.p2align 3
.L290:
	vmovsd	-1248(%rbp), %xmm13
	vfmadd231sd	-392(%rbp), %xmm13, %xmm8
	vfmadd231sd	-384(%rbp), %xmm13, %xmm0
.L211:
	salq	$6, %r8
	vmovsd	-1240(%rbp), %xmm13
	leaq	-448(%rbp,%r8), %rax
	vfmadd231sd	8(%rax), %xmm13, %xmm8
	vfmadd231sd	16(%rax), %xmm13, %xmm0
	jmp	.L212
	.p2align 4,,10
	.p2align 3
.L286:
	vmovsd	-1248(%rbp), %xmm6
	vfmadd231sd	-392(%rbp), %xmm6, %xmm3
	vfmadd231sd	-384(%rbp), %xmm6, %xmm5
.L187:
	movq	%r11, %rdi
	vmovsd	-1240(%rbp), %xmm6
	salq	$6, %rdi
	leaq	-448(%rbp,%rdi), %rdi
	vfmadd231sd	8(%rdi), %xmm6, %xmm3
	vfmadd231sd	16(%rdi), %xmm6, %xmm5
	jmp	.L188
	.p2align 4,,10
	.p2align 3
.L288:
	vmovsd	-1256(%rbp), %xmm3
	vxorpd	%xmm5, %xmm5, %xmm5
	vmovapd	%xmm3, %xmm8
	vfmadd132sd	-472(%rbp), %xmm5, %xmm8
	vfmadd231sd	-464(%rbp), %xmm3, %xmm5
	vmovsd	-1248(%rbp), %xmm3
	vfmadd231sd	-456(%rbp), %xmm3, %xmm8
	vfmadd132sd	-448(%rbp), %xmm5, %xmm3
.L180:
	movq	%r11, %rdi
	vmovsd	-1240(%rbp), %xmm5
	salq	$6, %rdi
	leaq	-448(%rbp,%rdi), %rdi
	vfmadd231sd	8(%rdi), %xmm5, %xmm8
	vfmadd231sd	16(%rdi), %xmm5, %xmm3
	jmp	.L182
	.p2align 4,,10
	.p2align 3
.L287:
	vmovsd	-1248(%rbp), %xmm7
	vfmadd231sd	-392(%rbp), %xmm7, %xmm5
	vfmadd231sd	-384(%rbp), %xmm7, %xmm6
.L193:
	salq	$6, %r11
	vmovsd	-1240(%rbp), %xmm7
	leaq	-448(%rbp,%r11), %r8
	vfmadd231sd	8(%r8), %xmm7, %xmm5
	vfmadd231sd	16(%r8), %xmm7, %xmm6
	jmp	.L194
	.p2align 4,,10
	.p2align 3
.L291:
	vmovsd	-1248(%rbp), %xmm5
	vfmadd231sd	-392(%rbp), %xmm5, %xmm1
	vfmadd231sd	-384(%rbp), %xmm5, %xmm0
.L199:
	movq	%r8, %rsi
	vmovsd	-1240(%rbp), %xmm5
	salq	$6, %rsi
	leaq	-448(%rbp,%rsi), %rsi
	vfmadd231sd	8(%rsi), %xmm5, %xmm1
	vfmadd231sd	16(%rsi), %xmm5, %xmm0
	jmp	.L200
	.p2align 4,,10
	.p2align 3
.L292:
	vmovsd	-1248(%rbp), %xmm8
	vfmadd231sd	-392(%rbp), %xmm8, %xmm5
	vfmadd231sd	-384(%rbp), %xmm8, %xmm0
.L205:
	movq	%r8, %rsi
	vmovsd	-1240(%rbp), %xmm8
	salq	$6, %rsi
	leaq	-448(%rbp,%rsi), %rsi
	vfmadd231sd	8(%rsi), %xmm8, %xmm5
	vfmadd231sd	16(%rsi), %xmm8, %xmm0
	jmp	.L206
	.p2align 4,,10
	.p2align 3
.L197:
	vmovsd	-1256(%rbp), %xmm0
	vxorpd	%xmm5, %xmm5, %xmm5
	vmovapd	%xmm0, %xmm1
	vfmadd132sd	-472(%rbp), %xmm5, %xmm1
	vfmadd231sd	-464(%rbp), %xmm0, %xmm5
	vmovsd	-1248(%rbp), %xmm0
	vfmadd231sd	-456(%rbp), %xmm0, %xmm1
	vfmadd132sd	-448(%rbp), %xmm5, %xmm0
	jmp	.L199
	.p2align 4,,10
	.p2align 3
.L185:
	vmovsd	-1256(%rbp), %xmm5
	vxorpd	%xmm6, %xmm6, %xmm6
	vmovapd	%xmm5, %xmm3
	vfmadd132sd	-472(%rbp), %xmm6, %xmm3
	vfmadd231sd	-464(%rbp), %xmm5, %xmm6
	vmovsd	-1248(%rbp), %xmm5
	vfmadd231sd	-456(%rbp), %xmm5, %xmm3
	vfmadd132sd	-448(%rbp), %xmm6, %xmm5
	jmp	.L187
	.p2align 4,,10
	.p2align 3
.L191:
	vmovsd	-1256(%rbp), %xmm6
	vxorpd	%xmm7, %xmm7, %xmm7
	vmovapd	%xmm6, %xmm5
	vfmadd132sd	-472(%rbp), %xmm7, %xmm5
	vfmadd231sd	-464(%rbp), %xmm6, %xmm7
	vmovsd	-1248(%rbp), %xmm6
	vfmadd231sd	-456(%rbp), %xmm6, %xmm5
	vfmadd132sd	-448(%rbp), %xmm7, %xmm6
	jmp	.L193
	.p2align 4,,10
	.p2align 3
.L203:
	vmovsd	-1256(%rbp), %xmm0
	vxorpd	%xmm8, %xmm8, %xmm8
	vmovapd	%xmm0, %xmm5
	vfmadd132sd	-464(%rbp), %xmm8, %xmm0
	vfmadd132sd	-472(%rbp), %xmm8, %xmm5
	vmovsd	-1248(%rbp), %xmm8
	vfmadd231sd	-456(%rbp), %xmm8, %xmm5
	vfmadd231sd	-448(%rbp), %xmm8, %xmm0
	jmp	.L205
	.p2align 4,,10
	.p2align 3
.L209:
	vmovsd	-1256(%rbp), %xmm0
	vxorpd	%xmm13, %xmm13, %xmm13
	vmovapd	%xmm0, %xmm8
	vfmadd132sd	-464(%rbp), %xmm13, %xmm0
	vfmadd132sd	-472(%rbp), %xmm13, %xmm8
	vmovsd	-1248(%rbp), %xmm13
	vfmadd231sd	-456(%rbp), %xmm13, %xmm8
	vfmadd231sd	-448(%rbp), %xmm13, %xmm0
	jmp	.L211
	.p2align 4,,10
	.p2align 3
.L289:
	vmovsd	-1248(%rbp), %xmm5
	vfmadd231sd	-392(%rbp), %xmm5, %xmm8
	vfmadd231sd	-384(%rbp), %xmm5, %xmm3
	jmp	.L180
	.p2align 4,,10
	.p2align 3
.L278:
	vzeroupper
.L168:
	movq	-56(%rbp), %rax
	subq	%fs:40, %rax
	jne	.L293
	vmovsd	-1424(%rbp), %xmm0
	addq	$1472, %rsp
	popq	%rbx
	popq	%r10
	.cfi_remember_state
	.cfi_def_cfa 10, 0
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	leaq	-8(%r10), %rsp
	.cfi_def_cfa 7, 8
	ret
.L228:
	.cfi_restore_state
	vmovsd	.LC19(%rip), %xmm2
	vmovsd	%xmm2, -1424(%rbp)
	jmp	.L168
.L293:
	call	__stack_chk_fail@PLT
	.cfi_endproc
.LFE5446:
	.size	nx_mg, .-nx_mg
	.p2align 4
	.globl	nx_try64
	.type	nx_try64, @function
nx_try64:
.LFB5450:
	.cfi_startproc
	endbr64
	leaq	8(%rsp), %r10
	.cfi_def_cfa 10, 0
	andq	$-32, %rsp
	pushq	-8(%r10)
	pushq	%rbp
	movq	%rsp, %rbp
	.cfi_escape 0x10,0x6,0x2,0x76,0
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%r10
	.cfi_escape 0xf,0x3,0x76,0x58,0x6
	.cfi_escape 0x10,0xf,0x2,0x76,0x78
	.cfi_escape 0x10,0xe,0x2,0x76,0x70
	.cfi_escape 0x10,0xd,0x2,0x76,0x68
	.cfi_escape 0x10,0xc,0x2,0x76,0x60
	pushq	%rbx
	subq	$4096, %rsp
	orq	$0, (%rsp)
	subq	$1056, %rsp
	.cfi_escape 0x10,0x3,0x2,0x76,0x50
	movq	(%r10), %rax
	movq	(%rcx), %r12
	movq	8(%rcx), %r13
	movq	(%rdx), %r14
	movq	8(%rdx), %r15
	movq	%rax, -5168(%rbp)
	movq	8(%r10), %rax
	movq	%r8, -5176(%rbp)
	movq	%r9, -5184(%rbp)
	movl	%edi, -5128(%rbp)
	movl	%esi, -5156(%rbp)
	movq	%rax, -5152(%rbp)
	movq	%r12, %rax
	movq	%fs:40, %rbx
	movq	%rbx, -56(%rbp)
	xorl	%ebx, %ebx
	addq	%r14, %rax
	movq	%rdx, -5136(%rbp)
	movq	%r13, %rdx
	adcq	%r15, %rdx
	movq	%rax, %rdi
	movq	%rcx, -5144(%rbp)
	movq	%rdx, %rsi
	call	__floatuntidf@PLT
	vmulsd	.LC29(%rip), %xmm0, %xmm1
	subq	%r14, %r12
	sbbq	%r15, %r13
	movq	%r12, %rdi
	movq	%r13, %rsi
	vmovsd	%xmm1, -5040(%rbp)
	call	__floatuntidf@PLT
	movq	-5144(%rbp), %rcx
	movq	-5136(%rbp), %r14
	vmovsd	%xmm0, -4920(%rbp)
	movq	16(%rcx), %r12
	movq	24(%rcx), %r13
	movq	24(%r14), %r15
	movq	16(%r14), %r14
	movq	%r12, %rax
	movq	%r13, %rdx
	addq	%r14, %rax
	adcq	%r15, %rdx
	movq	%rax, %rdi
	movq	%rdx, %rsi
	call	__floatuntidf@PLT
	vmulsd	.LC29(%rip), %xmm0, %xmm3
	subq	%r14, %r12
	sbbq	%r15, %r13
	movq	%r12, %rdi
	movq	%r13, %rsi
	vmovsd	%xmm3, -5024(%rbp)
	call	__floatuntidf@PLT
	movq	-5136(%rbp), %r14
	movq	-5144(%rbp), %rcx
	vmovsd	%xmm0, -4976(%rbp)
	movq	40(%r14), %r15
	movq	32(%r14), %r14
	movq	32(%rcx), %r12
	movq	40(%rcx), %r13
	movq	%r14, %rax
	movq	%r15, %rdx
	addq	%r12, %rax
	adcq	%r13, %rdx
	movq	%rax, %rdi
	movq	%rdx, %rsi
	call	__floatuntidf@PLT
	vmulsd	.LC29(%rip), %xmm0, %xmm2
	subq	%r14, %r12
	sbbq	%r15, %r13
	movq	%r12, %rdi
	movq	%r13, %rsi
	vmovsd	%xmm2, -5008(%rbp)
	call	__floatuntidf@PLT
	movq	-5136(%rbp), %r14
	vmovsd	%xmm0, -4944(%rbp)
	movq	56(%r14), %r15
	movq	48(%r14), %r14
	movq	-5144(%rbp), %rcx
	movq	%r14, %rax
	movq	%r15, %rdx
	movq	48(%rcx), %r12
	movq	56(%rcx), %r13
	addq	%r12, %rax
	adcq	%r13, %rdx
	movq	%rax, %rdi
	movq	%rdx, %rsi
	call	__floatuntidf@PLT
	vmovsd	.LC23(%rip), %xmm3
	subq	%r14, %r12
	vfmadd132sd	.LC29(%rip), %xmm3, %xmm0
	vmovsd	-5008(%rbp), %xmm2
	sbbq	%r15, %r13
	vmovsd	-5040(%rbp), %xmm1
	movq	%r12, %rdi
	movq	%r13, %rsi
	vunpcklpd	%xmm0, %xmm2, %xmm2
	vmovhpd	-5024(%rbp), %xmm1, %xmm0
	vinsertf128	$0x1, %xmm2, %ymm0, %ymm0
	vmovapd	%ymm0, -4912(%rbp)
	vzeroupper
	call	__floatuntidf@PLT
	vmovsd	-4944(%rbp), %xmm3
	movq	-5144(%rbp), %r13
	movq	-5136(%rbp), %r14
	vunpcklpd	%xmm0, %xmm3, %xmm1
	vmovsd	-4920(%rbp), %xmm3
	vmovhpd	-4976(%rbp), %xmm3, %xmm0
	movq	64(%r13), %rax
	vinsertf128	$0x1, %xmm1, %ymm0, %ymm0
	movq	64(%r14), %r8
	movq	72(%r14), %r9
	vbroadcastsd	.LC29(%rip), %ymm1
	movq	72(%r13), %rdx
	movq	%rax, %r11
	movq	%rax, -4944(%rbp)
	subq	%r8, %r11
	movq	%r8, -4976(%rbp)
	vmulpd	%ymm1, %ymm0, %ymm0
	movq	%rdx, -4936(%rbp)
	movq	%rdx, %r12
	movq	%r11, %rdi
	movq	%r9, -4968(%rbp)
	sbbq	%r9, %r12
	movq	%r12, %rsi
	vmovapd	%ymm0, -4848(%rbp)
	vzeroupper
	call	__floatuntidf@PLT
	movq	-4976(%rbp), %r8
	movq	-4944(%rbp), %rax
	movq	88(%r14), %r15
	movq	80(%r14), %r14
	vmovsd	%xmm0, -4920(%rbp)
	movq	-4968(%rbp), %r9
	movq	-4936(%rbp), %rdx
	addq	%r8, %rax
	movq	80(%r13), %r12
	movq	%rax, %rdi
	movq	88(%r13), %r13
	adcq	%r9, %rdx
	movq	%rdx, %rsi
	call	__floatuntidf@PLT
	movq	%r14, %rax
	movq	%r15, %rdx
	addq	%r12, %rax
	vmovsd	%xmm0, -4976(%rbp)
	adcq	%r13, %rdx
	movq	%rax, %rdi
	movq	%rdx, %rsi
	call	__floatuntidf@PLT
	vmovsd	-4976(%rbp), %xmm3
	vmovddup	.LC29(%rip), %xmm1
	subq	%r14, %r12
	sbbq	%r15, %r13
	movq	%r12, %rdi
	vunpcklpd	%xmm0, %xmm3, %xmm0
	movq	%r13, %rsi
	vfmadd213pd	.LC32(%rip), %xmm1, %xmm0
	vmovapd	%xmm0, -4880(%rbp)
	call	__floatuntidf@PLT
	vmovsd	-4920(%rbp), %xmm3
	movq	-5136(%rbp), %r14
	vmovapd	.LC31(%rip), %xmm1
	movq	-5144(%rbp), %r13
	movq	104(%r14), %r15
	vunpcklpd	%xmm0, %xmm3, %xmm0
	movq	96(%r14), %r14
	movq	96(%r13), %r12
	vmulpd	%xmm1, %xmm0, %xmm0
	movq	104(%r13), %r13
	movq	%r14, %rax
	movq	%r15, %rdx
	addq	%r12, %rax
	adcq	%r13, %rdx
	movq	%rax, %rdi
	movq	%rdx, %rsi
	vmovapd	%xmm0, -4816(%rbp)
	call	__floatuntidf@PLT
	vmovsd	.LC23(%rip), %xmm3
	subq	%r14, %r12
	vfmadd132sd	.LC29(%rip), %xmm3, %xmm0
	sbbq	%r15, %r13
	movq	%r12, %rdi
	leaq	-3632(%rbp), %r15
	movq	%r13, %rsi
	vmovsd	%xmm0, -4864(%rbp)
	call	__floatuntidf@PLT
	vmulsd	.LC29(%rip), %xmm0, %xmm0
	movq	-5152(%rbp), %rax
	leaq	-3432(%rbp), %rdi
	movq	.LC19(%rip), %rcx
	leaq	-4848(%rbp), %r8
	movq	%rcx, (%rax)
	movq	%rbx, %rax
	movl	$32, %ecx
	vmovsd	%xmm0, -4800(%rbp)
	vpxor	%xmm0, %xmm0, %xmm0
	vmovdqa	%ymm0, -3632(%rbp)
	movl	-5156(%rbp), %edx
	movl	-5128(%rbp), %esi
	rep stosq
	movl	$32, %ecx
	leaq	-3048(%rbp), %rdi
	movl	$0, -3440(%rbp)
	rep stosq
	leaq	-2792(%rbp), %rdi
	movl	$32, %ecx
	movl	$0, -3436(%rbp)
	rep stosq
	vmovdqa	%ymm0, -3600(%rbp)
	leaq	-4912(%rbp), %rcx
	movq	%r15, %rdi
	movq	$0x000000000, -2376(%rbp)
	vmovdqu	%ymm0, -3176(%rbp)
	vmovdqu	%ymm0, -3144(%rbp)
	vmovdqu	%ymm0, -3112(%rbp)
	vmovdqu	%ymm0, -3080(%rbp)
	vzeroupper
	call	_ZL4fsetR2fliiPKdS2_
	testl	%eax, %eax
	je	.L1209
	movl	%eax, %r9d
	movq	-3440(%rbp), %rax
	leaq	-2368(%rbp), %rdi
	movl	$288, %ecx
	vmovsd	-2376(%rbp), %xmm5
	movl	%r9d, -5160(%rbp)
	leaq	-2368(%rbp), %r12
	leaq	-4400(%rbp), %r14
	vmovq	%rax, %xmm3
	movq	%rax, -4928(%rbp)
	movq	%rbx, %rax
	movl	%r9d, %edx
	rep stosq
	leaq	-4400(%rbp), %rdi
	movl	$96, %ecx
	vpextrd	$1, %xmm3, -5124(%rbp)
	rep stosq
	movl	$3, %esi
	movl	$2, %r10d
	movq	.LC1(%rip), %rax
	vmovsd	%xmm5, -4944(%rbp)
	leaq	-4784(%rbp), %r13
	movq	%rax, -4920(%rbp)
	jmp	.L1262
	.p2align 4,,10
	.p2align 3
.L1351:
	vucomisd	%xmm0, %xmm5
	jp	.L1210
	jne	.L1210
.L1212:
	vmovsd	.LC1(%rip), %xmm1
.L1215:
	vmovsd	-4920(%rbp), %xmm0
	addl	$1, %ebx
	call	fmax@PLT
	vmovsd	%xmm0, -4920(%rbp)
	cmpl	$48, %ebx
	je	.L1261
	movl	%ebx, %eax
	addq	$8, %r13
	addq	$48, %r12
	addq	$16, %r14
	sarl	$2, %eax
	leaq	_ZL3ORD(%rip), %rdx
	cltq
	salq	$4, %rax
	addq	%rdx, %rax
	movl	(%rax), %edx
	movl	4(%rax), %r10d
	movl	8(%rax), %esi
.L1262:
	movq	.LC1(%rip), %rax
	vxorpd	%xmm0, %xmm0, %xmm0
	movq	%rax, 0(%r13)
	movslq	%edx, %rax
	movq	%rax, %rcx
	salq	$4, %rcx
	vmovupd	456(%rcx,%r15), %xmm10
	vucomisd	%xmm0, %xmm10
	vunpckhpd	%xmm10, %xmm10, %xmm5
	vmovapd	%xmm10, %xmm3
	jp	.L1210
	je	.L1351
.L1210:
	vmulsd	%xmm5, %xmm5, %xmm7
	movq	%rax, %rcx
	vpermilpd	$1, %xmm10, %xmm13
	vmovsd	.LC20(%rip), %xmm8
	salq	$4, %rcx
	vmovsd	-3168(%rcx,%rbp), %xmm6
	leaq	32(%rax), %rcx
	salq	$4, %rcx
	vmovupd	8(%r15,%rcx), %xmm1
	leaq	-3632(%rbp,%rcx), %rcx
	vfmadd231sd	%xmm3, %xmm3, %xmm7
	vmovsd	8(%rcx), %xmm4
	vpermilpd	$3, %xmm1, %xmm0
	vpermilpd	$0, %xmm1, %xmm1
	vmulpd	%xmm10, %xmm1, %xmm1
	vmovddup	%xmm7, %xmm2
	vfmsubadd132pd	%xmm13, %xmm1, %xmm0
	vmovsd	16(%rcx), %xmm1
	vdivpd	%xmm2, %xmm0, %xmm0
	vmovapd	%xmm0, %xmm2
	vandpd	.LC2(%rip), %xmm2, %xmm2
	vmovapd	%xmm0, (%r14)
	vcomisd	%xmm2, %xmm8
	jbe	.L1212
	vunpckhpd	%xmm0, %xmm0, %xmm2
	vandpd	.LC2(%rip), %xmm2, %xmm2
	vcomisd	%xmm2, %xmm8
	jbe	.L1212
	vmulsd	%xmm6, %xmm4, %xmm4
	vmovapd	%xmm1, %xmm2
	vmulpd	.LC33(%rip), %xmm0, %xmm0
	vfmsub132sd	%xmm3, %xmm4, %xmm2
	vroundpd	$12, %xmm0, %xmm0
	vmulpd	.LC34(%rip), %xmm0, %xmm0
	vdivsd	%xmm7, %xmm2, %xmm2
	vunpckhpd	%xmm0, %xmm0, %xmm14
	vmovapd	%xmm0, (%r14)
	vmulsd	.LC21(%rip), %xmm2, %xmm2
	vroundsd	$12, %xmm2, %xmm2, %xmm2
	vmulsd	.LC22(%rip), %xmm2, %xmm2
	testb	$2, %bl
	jne	.L1283
	movl	-5124(%rbp), %r9d
	movl	-4928(%rbp), %ecx
.L1217:
	movslq	%r9d, %rdi
	vmovapd	%xmm0, %xmm15
	vunpcklpd	%xmm2, %xmm0, %xmm4
	vmovsd	-3568(%rbp,%rdi,8), %xmm1
	cmpl	%edx, %r9d
	je	.L1352
	vmulsd	%xmm1, %xmm0, %xmm0
	vaddsd	%xmm1, %xmm1, %xmm7
	leaq	52(%rdi,%rax,4), %r8
	vmulsd	%xmm1, %xmm2, %xmm2
	salq	$4, %r8
	vmovddup	%xmm1, %xmm6
	vmovddup	%xmm7, %xmm7
	vunpcklpd	%xmm0, %xmm2, %xmm2
	vmovupd	8(%r15,%r8), %xmm0
	vmulpd	%xmm0, %xmm7, %xmm8
	vpermilpd	$1, %xmm0, %xmm0
	vfmadd132pd	%xmm7, %xmm2, %xmm0
	vfmadd132pd	%xmm6, %xmm8, %xmm4
	vmovapd	%xmm0, -5040(%rbp)
	vmovapd	%xmm4, -4976(%rbp)
	vmovapd	%xmm4, %xmm7
.L1224:
	vunpckhpd	%xmm7, %xmm7, %xmm11
	vmovlpd	%xmm7, -5056(%rbp)
	cmpl	%r10d, %r9d
	je	.L1353
	movslq	%r10d, %r8
	vaddsd	%xmm1, %xmm1, %xmm4
	leaq	52(%rdi,%r8,4), %r11
	salq	$4, %r11
	leaq	-3632(%rbp,%r11), %r11
	vmulsd	16(%r11), %xmm4, %xmm9
	vmulsd	8(%r11), %xmm4, %xmm4
	vfmadd231sd	%xmm1, %xmm14, %xmm9
	vfmadd231sd	%xmm1, %xmm15, %xmm4
.L1230:
	vmovddup	%xmm4, %xmm6
	vmovddup	%xmm9, %xmm2
	vmovapd	%xmm6, -5024(%rbp)
	cmpl	%esi, %r9d
	je	.L1354
	movslq	%esi, %r9
	vaddsd	%xmm1, %xmm1, %xmm6
	leaq	52(%rdi,%r9,4), %rdi
	salq	$4, %rdi
	leaq	-3632(%rbp,%rdi), %rdi
	vmulsd	16(%rdi), %xmm6, %xmm0
	vmulsd	8(%rdi), %xmm6, %xmm6
	vfmadd231sd	%xmm1, %xmm15, %xmm6
	vfmadd132sd	%xmm14, %xmm0, %xmm1
.L1236:
	vmulpd	%xmm10, %xmm2, %xmm7
	leaq	28(%r9), %rdi
	salq	$4, %rdi
	leaq	-3632(%rbp,%rdi), %rdi
	vmovsd	16(%rdi), %xmm8
	vpermilpd	$1, %xmm7, %xmm0
	vmovapd	%xmm7, -5120(%rbp)
	vmovsd	8(%rdi), %xmm7
	vfmaddsub132pd	-5024(%rbp), %xmm0, %xmm10
	movq	%r8, %rdi
	vmulsd	%xmm9, %xmm7, %xmm0
	salq	$4, %rdi
	vmulsd	%xmm9, %xmm8, %xmm9
	vfmsub231sd	%xmm4, %xmm7, %xmm9
	vfmadd132sd	%xmm8, %xmm0, %xmm4
	vmovupd	456(%rdi,%r15), %xmm0
	movslq	%ecx, %rdi
	vpermilpd	$3, %xmm0, %xmm12
	vpermilpd	$0, %xmm0, %xmm2
	vmovlpd	%xmm0, -5008(%rbp)
	vunpckhpd	%xmm0, %xmm0, %xmm0
	vmovapd	%xmm12, -5088(%rbp)
	vmulpd	-5040(%rbp), %xmm12, %xmm12
	vfmaddsub231pd	-4976(%rbp), %xmm2, %xmm12
	vmovapd	%xmm2, -5104(%rbp)
	vmulsd	-5008(%rbp), %xmm1, %xmm2
	vsubpd	%xmm12, %xmm10, %xmm12
	vmovsd	%xmm2, -5048(%rbp)
	vmulsd	%xmm0, %xmm1, %xmm2
	vfmadd213sd	-5048(%rbp), %xmm6, %xmm0
	vfmsub231sd	-5008(%rbp), %xmm6, %xmm2
	vmovapd	%xmm12, -5072(%rbp)
	vunpckhpd	%xmm12, %xmm12, %xmm10
	vsubsd	%xmm4, %xmm0, %xmm0
	vmulsd	%xmm5, %xmm6, %xmm4
	vmulsd	%xmm5, %xmm1, %xmm5
	vsubsd	%xmm9, %xmm2, %xmm2
	vfmadd231sd	%xmm3, %xmm1, %xmm4
	vmulsd	%xmm11, %xmm7, %xmm1
	vfmsub132sd	%xmm3, %xmm5, %xmm6
	vmovsd	-5056(%rbp), %xmm5
	vmulsd	%xmm11, %xmm8, %xmm11
	vfmadd132sd	%xmm5, %xmm1, %xmm8
	vfmsub132sd	%xmm5, %xmm11, %xmm7
	vmovsd	-3568(%rbp,%rdi,8), %xmm5
	vsubsd	%xmm4, %xmm8, %xmm8
	vsubsd	%xmm6, %xmm7, %xmm7
	cmpl	%esi, %ecx
	je	.L1355
	leaq	52(%rdi,%r9,4), %rsi
	vaddsd	%xmm5, %xmm5, %xmm3
	salq	$4, %rsi
	leaq	-3632(%rbp,%rsi), %rsi
	vmulsd	16(%rsi), %xmm3, %xmm1
	vmulsd	8(%rsi), %xmm3, %xmm3
	vfmadd231sd	%xmm5, %xmm14, %xmm1
	vfmadd231sd	%xmm5, %xmm15, %xmm3
.L1242:
	vmulsd	%xmm10, %xmm3, %xmm4
	vmulsd	%xmm10, %xmm1, %xmm10
	vfmadd132sd	%xmm12, %xmm4, %xmm1
	vfmsub132sd	%xmm12, %xmm10, %xmm3
	vmovapd	%xmm1, %xmm11
	cmpl	%r10d, %ecx
	je	.L1356
	leaq	52(%rdi,%r8,4), %rsi
	vaddsd	%xmm5, %xmm5, %xmm1
	salq	$4, %rsi
	leaq	-3632(%rbp,%rsi), %rsi
	vmulsd	16(%rsi), %xmm1, %xmm6
	vmulsd	8(%rsi), %xmm1, %xmm1
	vfmadd231sd	%xmm5, %xmm14, %xmm6
	vfmadd231sd	%xmm5, %xmm15, %xmm1
.L1248:
	vmulsd	%xmm1, %xmm8, %xmm4
	vmulsd	%xmm6, %xmm8, %xmm9
	vfmadd132sd	%xmm7, %xmm4, %xmm6
	vfmsub132sd	%xmm7, %xmm9, %xmm1
	cmpl	%edx, %ecx
	je	.L1357
	leaq	52(%rdi,%rax,4), %rax
	vaddsd	%xmm5, %xmm5, %xmm4
	salq	$4, %rax
	leaq	-3632(%rbp,%rax), %rax
	vmulsd	16(%rax), %xmm4, %xmm9
	vmulsd	8(%rax), %xmm4, %xmm4
	vfmadd231sd	%xmm5, %xmm15, %xmm4
	vfmadd132sd	%xmm14, %xmm9, %xmm5
.L1254:
	vmulsd	%xmm5, %xmm0, %xmm10
	vmulsd	%xmm4, %xmm0, %xmm9
	vfmsub132sd	%xmm2, %xmm10, %xmm4
	vfmadd132sd	%xmm2, %xmm9, %xmm5
	vaddsd	%xmm4, %xmm1, %xmm1
	vaddsd	%xmm6, %xmm5, %xmm5
	vaddsd	%xmm3, %xmm1, %xmm1
	vxorpd	%xmm3, %xmm3, %xmm3
	vaddsd	%xmm11, %xmm5, %xmm5
	vucomisd	%xmm3, %xmm1
	jp	.L1255
	jne	.L1255
	vucomisd	%xmm3, %xmm5
	jp	.L1255
	je	.L1212
.L1255:
	vmovapd	-5088(%rbp), %xmm6
	vmulpd	-4976(%rbp), %xmm6, %xmm3
	vunpcklpd	%xmm2, %xmm0, %xmm9
	vmovapd	-5104(%rbp), %xmm6
	vmovapd	-5024(%rbp), %xmm4
	vfmsubadd231pd	-5040(%rbp), %xmm6, %xmm3
	vfmsubadd213pd	-5120(%rbp), %xmm13, %xmm4
	vxorpd	.LC7(%rip), %xmm5, %xmm6
	vsubpd	%xmm3, %xmm4, %xmm4
	vunpcklpd	%xmm7, %xmm8, %xmm3
	vunpcklpd	%xmm8, %xmm7, %xmm7
	vinsertf128	$0x1, %xmm3, %ymm9, %ymm9
	vunpcklpd	%xmm0, %xmm2, %xmm3
	vinsertf128	$0x1, %xmm7, %ymm3, %ymm7
	testb	$1, %bl
	je	.L1258
	vxorpd	%xmm3, %xmm3, %xmm3
	vmovapd	%xmm5, %xmm6
	vfnmsub132sd	%xmm3, %xmm1, %xmm6
	vfmsub132sd	%xmm3, %xmm5, %xmm1
.L1258:
	vmovddup	%xmm6, %xmm5
	vmovddup	%xmm1, %xmm3
	vmulpd	%xmm4, %xmm5, %xmm4
	vbroadcastsd	%xmm6, %ymm5
	vmulpd	%ymm9, %ymm5, %ymm5
	vfmaddsub132pd	-5072(%rbp), %xmm4, %xmm3
	vbroadcastsd	%xmm1, %ymm4
	vfmaddsub132pd	%ymm7, %ymm5, %ymm4
	vmovapd	%xmm3, -5024(%rbp)
	vmulsd	%xmm1, %xmm0, %xmm5
	vmulsd	%xmm6, %xmm0, %xmm0
	vmovapd	%ymm4, -4976(%rbp)
	vfmsub132sd	%xmm2, %xmm0, %xmm1
	vfmadd132sd	%xmm6, %xmm5, %xmm2
	vandpd	.LC2(%rip), %xmm2, %xmm2
	vandpd	.LC2(%rip), %xmm1, %xmm1
	vaddsd	%xmm1, %xmm2, %xmm0
	vxorpd	%xmm1, %xmm1, %xmm1
	vzeroupper
	call	fmax@PLT
	vmovapd	-4976(%rbp), %ymm4
	vmovapd	%xmm0, %xmm1
	vextractf128	$0x1, %ymm4, %xmm2
	vmovupd	%ymm4, (%r12)
	vunpckhpd	%xmm2, %xmm2, %xmm5
	vandpd	.LC2(%rip), %xmm2, %xmm2
	vandpd	.LC2(%rip), %xmm5, %xmm5
	vmovapd	%ymm4, -5008(%rbp)
	vaddsd	%xmm2, %xmm5, %xmm0
	vzeroupper
	call	fmax@PLT
	vmovapd	-5024(%rbp), %xmm3
	vmovapd	%xmm0, %xmm2
	vunpckhpd	%xmm3, %xmm3, %xmm1
	vmovapd	%xmm3, %xmm0
	vandpd	.LC2(%rip), %xmm1, %xmm1
	vmovapd	%xmm3, 32(%r12)
	vandpd	.LC2(%rip), %xmm0, %xmm0
	vmovapd	%xmm3, -4976(%rbp)
	vaddsd	%xmm0, %xmm1, %xmm1
	vmovapd	%xmm2, %xmm0
	call	fmax@PLT
	vmovapd	%xmm0, %xmm1
	vxorpd	%xmm0, %xmm0, %xmm0
	vcomisd	%xmm0, %xmm1
	jbe	.L1212
	vmovsd	.LC24(%rip), %xmm0
	vcomisd	%xmm1, %xmm0
	jbe	.L1212
	vmovsd	.LC25(%rip), %xmm0
	movl	%ebx, %esi
	movq	-4928(%rbp), %rax
	leaq	_ZL3ORD(%rip), %rdx
	sarl	$2, %esi
	vmovsd	-4944(%rbp), %xmm6
	movq	%r15, %rdi
	vdivsd	%xmm1, %xmm0, %xmm0
	movq	%rax, -3440(%rbp)
	movslq	%ebx, %rax
	movslq	%esi, %rsi
	salq	$4, %rax
	salq	$4, %rsi
	vmovsd	%xmm6, -2376(%rbp)
	addq	%rdx, %rsi
	movq	%r12, %rdx
	vbroadcastsd	%xmm0, %ymm1
	vmovddup	%xmm0, %xmm0
	vmulpd	-5008(%rbp), %ymm1, %ymm1
	vmulpd	-4976(%rbp), %xmm0, %xmm0
	vroundpd	$12, %ymm1, %ymm1
	vmovupd	%ymm1, (%r12)
	vmovsd	-4392(%rbp,%rax), %xmm1
	vroundpd	$12, %xmm0, %xmm0
	vmovapd	%xmm0, 32(%r12)
	vmovsd	-4400(%rbp,%rax), %xmm0
	vzeroupper
	call	_ZL2ckRK2flPKiPKSt7complexIdES5_
	vmovapd	%xmm0, %xmm1
	vmovsd	%xmm0, 0(%r13)
	jmp	.L1215
	.p2align 4,,10
	.p2align 3
.L1283:
	movl	-4928(%rbp), %r9d
	movl	-5124(%rbp), %ecx
	jmp	.L1217
	.p2align 4,,10
	.p2align 3
.L1357:
	testl	%ecx, %ecx
	je	.L1250
	leaq	13(%rdi), %rax
	vmovsd	-3568(%rbp), %xmm9
	vxorpd	%xmm10, %xmm10, %xmm10
	salq	$6, %rax
	leaq	-3632(%rbp,%rax), %rax
	vmovapd	%xmm9, %xmm4
	vfmadd132sd	16(%rax), %xmm10, %xmm9
	vfmadd132sd	8(%rax), %xmm10, %xmm4
	cmpl	$1, %ecx
	je	.L1358
	movq	%rdi, %rax
	vmovsd	-3560(%rbp), %xmm10
	salq	$6, %rax
	leaq	-48(%rbp,%rax), %rax
	vfmadd231sd	-2728(%rax), %xmm10, %xmm4
	vfmadd231sd	-2720(%rax), %xmm10, %xmm9
	cmpl	$2, %ecx
	je	.L1252
	vmovsd	-3552(%rbp), %xmm10
	vfmadd231sd	-2712(%rax), %xmm10, %xmm4
	vfmadd231sd	-2704(%rax), %xmm10, %xmm9
	cmpl	$3, %ecx
	jne	.L1252
.L1253:
	vmulsd	.LC23(%rip), %xmm9, %xmm9
	vmovsd	-4944(%rbp), %xmm12
	vmulsd	.LC23(%rip), %xmm4, %xmm4
	vsubsd	%xmm5, %xmm12, %xmm5
	vfnmadd231sd	%xmm5, %xmm15, %xmm4
	vfnmadd132sd	%xmm14, %xmm9, %xmm5
	jmp	.L1254
	.p2align 4,,10
	.p2align 3
.L1352:
	vmovddup	%xmm2, %xmm2
	vunpcklpd	%xmm0, %xmm2, %xmm2
	testl	%r9d, %r9d
	je	.L1359
	movq	%rdi, %r8
	vmovddup	-3568(%rbp), %xmm0
	vxorpd	%xmm6, %xmm6, %xmm6
	salq	$6, %r8
	vfmadd132pd	840(%r15,%r8), %xmm6, %xmm0
	cmpl	$1, %r9d
	je	.L1360
	movq	%rdi, %r8
	vmovddup	-3560(%rbp), %xmm6
	salq	$6, %r8
	vfmadd132pd	856(%r15,%r8), %xmm0, %xmm6
	vpermilpd	$1, %xmm6, %xmm7
	cmpl	$2, %r9d
	je	.L1220
	vmovddup	-3552(%rbp), %xmm0
	vfmadd231pd	872(%r15,%r8), %xmm0, %xmm6
	vpermilpd	$1, %xmm6, %xmm7
	cmpl	$3, %r9d
	jne	.L1220
.L1223:
	vmovsd	-4944(%rbp), %xmm0
	vsubsd	%xmm1, %xmm0, %xmm0
	vmovddup	%xmm0, %xmm0
	vmulpd	%xmm0, %xmm2, %xmm2
	vmulpd	%xmm0, %xmm4, %xmm0
	vfmsub132pd	.LC32(%rip), %xmm2, %xmm7
	vfmsub132pd	.LC32(%rip), %xmm0, %xmm6
	vmovapd	%xmm7, -5040(%rbp)
	vmovapd	%xmm6, -4976(%rbp)
	vmovapd	%xmm6, %xmm7
	jmp	.L1224
	.p2align 4,,10
	.p2align 3
.L1356:
	testl	%ecx, %ecx
	je	.L1244
	leaq	13(%rdi), %rsi
	vmovsd	-3568(%rbp), %xmm4
	vxorpd	%xmm6, %xmm6, %xmm6
	salq	$6, %rsi
	leaq	-3632(%rbp,%rsi), %rsi
	vmovapd	%xmm4, %xmm1
	vfmadd132sd	16(%rsi), %xmm6, %xmm4
	vfmadd132sd	8(%rsi), %xmm6, %xmm1
	cmpl	$1, %ecx
	je	.L1361
	movq	%rdi, %rsi
	vmovsd	-3560(%rbp), %xmm6
	salq	$6, %rsi
	leaq	-48(%rbp,%rsi), %rsi
	vfmadd231sd	-2728(%rsi), %xmm6, %xmm1
	vfmadd231sd	-2720(%rsi), %xmm6, %xmm4
	cmpl	$2, %ecx
	je	.L1246
	vmovsd	-3552(%rbp), %xmm6
	vfmadd231sd	-2712(%rsi), %xmm6, %xmm1
	vfmadd231sd	-2704(%rsi), %xmm6, %xmm4
	cmpl	$3, %ecx
	jne	.L1246
.L1247:
	vmulsd	.LC23(%rip), %xmm4, %xmm4
	vmovsd	-4944(%rbp), %xmm6
	vmulsd	.LC23(%rip), %xmm1, %xmm1
	vsubsd	%xmm5, %xmm6, %xmm6
	vfnmadd231sd	%xmm6, %xmm15, %xmm1
	vfnmadd132sd	%xmm14, %xmm4, %xmm6
	jmp	.L1248
	.p2align 4,,10
	.p2align 3
.L1354:
	testl	%esi, %esi
	je	.L1232
	leaq	13(%rdi), %r9
	vmovsd	-3568(%rbp), %xmm7
	vxorpd	%xmm0, %xmm0, %xmm0
	salq	$6, %r9
	leaq	-3632(%rbp,%r9), %r9
	vmovapd	%xmm7, %xmm6
	vfmadd132sd	16(%r9), %xmm0, %xmm7
	vfmadd132sd	8(%r9), %xmm0, %xmm6
	cmpl	$1, %esi
	je	.L1362
	movq	%rdi, %r9
	vmovsd	-3560(%rbp), %xmm0
	salq	$6, %r9
	leaq	-48(%rbp,%r9), %r9
	vfmadd231sd	-2728(%r9), %xmm0, %xmm6
	vfmadd132sd	-2720(%r9), %xmm7, %xmm0
	cmpl	$2, %esi
	je	.L1234
	vmovsd	-3552(%rbp), %xmm7
	vfmadd231sd	-2712(%r9), %xmm7, %xmm6
	vfmadd231sd	-2704(%r9), %xmm7, %xmm0
	cmpl	$3, %esi
	jne	.L1234
.L1235:
	vmulsd	.LC23(%rip), %xmm0, %xmm0
	vmovsd	-4944(%rbp), %xmm7
	movslq	%esi, %r9
	vmulsd	.LC23(%rip), %xmm6, %xmm6
	vsubsd	%xmm1, %xmm7, %xmm1
	vfnmadd231sd	%xmm1, %xmm15, %xmm6
	vfnmadd132sd	%xmm14, %xmm0, %xmm1
	jmp	.L1236
	.p2align 4,,10
	.p2align 3
.L1353:
	testl	%r9d, %r9d
	je	.L1226
	leaq	13(%rdi), %r8
	vmovsd	-3568(%rbp), %xmm0
	vxorpd	%xmm2, %xmm2, %xmm2
	salq	$6, %r8
	leaq	-3632(%rbp,%r8), %r8
	vmovapd	%xmm0, %xmm4
	vfmadd132sd	16(%r8), %xmm2, %xmm0
	vfmadd132sd	8(%r8), %xmm2, %xmm4
	cmpl	$1, %r9d
	je	.L1363
	movq	%rdi, %r8
	vmovsd	-3560(%rbp), %xmm2
	salq	$6, %r8
	leaq	-48(%rbp,%r8), %r8
	vfmadd231sd	-2728(%r8), %xmm2, %xmm4
	vfmadd231sd	-2720(%r8), %xmm2, %xmm0
	cmpl	$2, %r9d
	je	.L1228
	vmovsd	-3552(%rbp), %xmm2
	vfmadd231sd	-2712(%r8), %xmm2, %xmm4
	vfmadd231sd	-2704(%r8), %xmm2, %xmm0
	cmpl	$3, %r9d
	jne	.L1228
.L1229:
	vmulsd	.LC23(%rip), %xmm0, %xmm0
	vmovsd	-4944(%rbp), %xmm7
	movslq	%r10d, %r8
	vmulsd	.LC23(%rip), %xmm4, %xmm4
	vsubsd	%xmm1, %xmm7, %xmm9
	vfnmadd231sd	%xmm9, %xmm15, %xmm4
	vfnmadd132sd	%xmm14, %xmm0, %xmm9
	jmp	.L1230
	.p2align 4,,10
	.p2align 3
.L1355:
	testl	%ecx, %ecx
	je	.L1238
	leaq	13(%r9), %rsi
	vmovsd	-3568(%rbp), %xmm1
	vxorpd	%xmm4, %xmm4, %xmm4
	salq	$6, %rsi
	leaq	-3632(%rbp,%rsi), %rsi
	vmovapd	%xmm1, %xmm3
	vfmadd132sd	8(%rsi), %xmm4, %xmm3
	vfmadd231sd	16(%rsi), %xmm1, %xmm4
	cmpl	$1, %ecx
	je	.L1364
	salq	$6, %r9
	vmovsd	-3560(%rbp), %xmm1
	leaq	-48(%rbp,%r9), %r9
	vfmadd231sd	-2728(%r9), %xmm1, %xmm3
	vfmadd231sd	-2720(%r9), %xmm1, %xmm4
	cmpl	$2, %ecx
	je	.L1240
	vmovsd	-3552(%rbp), %xmm1
	vfmadd231sd	-2712(%r9), %xmm1, %xmm3
	vfmadd231sd	-2704(%r9), %xmm1, %xmm4
	cmpl	$3, %ecx
	jne	.L1240
.L1241:
	vmulsd	.LC23(%rip), %xmm4, %xmm4
	vmovsd	-4944(%rbp), %xmm6
	vmulsd	.LC23(%rip), %xmm3, %xmm3
	vsubsd	%xmm5, %xmm6, %xmm1
	vfnmadd231sd	%xmm1, %xmm15, %xmm3
	vfnmadd132sd	%xmm14, %xmm4, %xmm1
	jmp	.L1242
.L1358:
	vmovsd	-3552(%rbp), %xmm10
	vfmadd231sd	-2696(%rbp), %xmm10, %xmm4
	vfmadd231sd	-2688(%rbp), %xmm10, %xmm9
.L1252:
	salq	$6, %rdi
	vmovsd	-3544(%rbp), %xmm10
	leaq	-2752(%rbp,%rdi), %rax
	vfmadd231sd	8(%rax), %xmm10, %xmm4
	vfmadd231sd	16(%rax), %xmm10, %xmm9
	jmp	.L1253
.L1364:
	vmovsd	-3552(%rbp), %xmm1
	vfmadd231sd	-2696(%rbp), %xmm1, %xmm3
	vfmadd231sd	-2688(%rbp), %xmm1, %xmm4
.L1240:
	movq	%rdi, %rsi
	vmovsd	-3544(%rbp), %xmm1
	salq	$6, %rsi
	leaq	-2752(%rbp,%rsi), %rsi
	vfmadd231sd	8(%rsi), %xmm1, %xmm3
	vfmadd231sd	16(%rsi), %xmm1, %xmm4
	jmp	.L1241
.L1361:
	vmovsd	-3552(%rbp), %xmm6
	vfmadd231sd	-2696(%rbp), %xmm6, %xmm1
	vfmadd231sd	-2688(%rbp), %xmm6, %xmm4
.L1246:
	movq	%rdi, %rsi
	vmovsd	-3544(%rbp), %xmm6
	salq	$6, %rsi
	leaq	-2752(%rbp,%rsi), %rsi
	vfmadd231sd	8(%rsi), %xmm6, %xmm1
	vfmadd231sd	16(%rsi), %xmm6, %xmm4
	jmp	.L1247
.L1362:
	vmovsd	-3552(%rbp), %xmm0
	vfmadd231sd	-2696(%rbp), %xmm0, %xmm6
	vfmadd132sd	-2688(%rbp), %xmm7, %xmm0
.L1234:
	salq	$6, %rdi
	vmovsd	-3544(%rbp), %xmm7
	leaq	-2752(%rbp,%rdi), %rdi
	vfmadd231sd	8(%rdi), %xmm7, %xmm6
	vfmadd231sd	16(%rdi), %xmm7, %xmm0
	jmp	.L1235
.L1360:
	vmovddup	-3552(%rbp), %xmm6
	vfmadd132pd	-2696(%rbp), %xmm0, %xmm6
	vpermilpd	$1, %xmm6, %xmm7
.L1220:
	movq	%rdi, %r8
	vmovddup	-3544(%rbp), %xmm8
	salq	$6, %r8
	vmovupd	888(%r15,%r8), %xmm0
	vpermilpd	$1, %xmm0, %xmm9
	vfmadd231pd	%xmm0, %xmm8, %xmm6
	vfmadd231pd	%xmm9, %xmm8, %xmm7
	jmp	.L1223
.L1363:
	vmovsd	-3552(%rbp), %xmm2
	vfmadd231sd	-2696(%rbp), %xmm2, %xmm4
	vfmadd231sd	-2688(%rbp), %xmm2, %xmm0
.L1228:
	movq	%rdi, %r8
	vmovsd	-3544(%rbp), %xmm2
	salq	$6, %r8
	leaq	-2752(%rbp,%r8), %r8
	vfmadd231sd	8(%r8), %xmm2, %xmm4
	vfmadd231sd	16(%r8), %xmm2, %xmm0
	jmp	.L1229
	.p2align 4,,10
	.p2align 3
.L1370:
	movl	$-1, %r8d
	movl	%r8d, (%r15)
	testl	%esi, %esi
	jne	.L1279
.L1281:
	movq	.LC1(%rip), %rax
	addq	$1, _ZL3NXF(%rip)
	movq	%rax, -4784(%rbp,%r14,8)
	subl	$1, %r12d
	jne	.L1263
.L1209:
	xorl	%eax, %eax
.L1208:
	movq	-56(%rbp), %rdx
	subq	%fs:40, %rdx
	jne	.L1365
	leaq	-48(%rbp), %rsp
	popq	%rbx
	popq	%r10
	.cfi_remember_state
	.cfi_def_cfa 10, 0
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	leaq	-8(%r10), %rsp
	.cfi_def_cfa 7, 8
	ret
.L1226:
	.cfi_restore_state
	vmovsd	-3560(%rbp), %xmm0
	vxorpd	%xmm2, %xmm2, %xmm2
	vmovapd	%xmm0, %xmm4
	vfmadd132sd	-2768(%rbp), %xmm2, %xmm0
	vfmadd132sd	-2776(%rbp), %xmm2, %xmm4
	vmovsd	-3552(%rbp), %xmm2
	vfmadd231sd	-2760(%rbp), %xmm2, %xmm4
	vfmadd231sd	-2752(%rbp), %xmm2, %xmm0
	jmp	.L1228
.L1250:
	vmovsd	-3560(%rbp), %xmm9
	vxorpd	%xmm10, %xmm10, %xmm10
	vmovapd	%xmm9, %xmm4
	vfmadd132sd	-2776(%rbp), %xmm10, %xmm4
	vfmadd231sd	-2768(%rbp), %xmm9, %xmm10
	vmovsd	-3552(%rbp), %xmm9
	vfmadd231sd	-2760(%rbp), %xmm9, %xmm4
	vfmadd132sd	-2752(%rbp), %xmm10, %xmm9
	jmp	.L1252
.L1238:
	vmovsd	-3560(%rbp), %xmm1
	vxorpd	%xmm4, %xmm4, %xmm4
	vmovapd	%xmm1, %xmm3
	vfmadd132sd	-2768(%rbp), %xmm4, %xmm1
	vfmadd132sd	-2776(%rbp), %xmm4, %xmm3
	vmovsd	-3552(%rbp), %xmm4
	vfmadd231sd	-2760(%rbp), %xmm4, %xmm3
	vfmadd132sd	-2752(%rbp), %xmm1, %xmm4
	jmp	.L1240
.L1232:
	vmovsd	-3560(%rbp), %xmm0
	vxorpd	%xmm7, %xmm7, %xmm7
	vmovapd	%xmm0, %xmm6
	vfmadd132sd	-2776(%rbp), %xmm7, %xmm6
	vfmadd231sd	-2768(%rbp), %xmm0, %xmm7
	vmovsd	-3552(%rbp), %xmm0
	vfmadd231sd	-2760(%rbp), %xmm0, %xmm6
	vfmadd132sd	-2752(%rbp), %xmm7, %xmm0
	jmp	.L1234
.L1244:
	vmovsd	-3560(%rbp), %xmm4
	vxorpd	%xmm6, %xmm6, %xmm6
	vmovapd	%xmm4, %xmm1
	vfmadd132sd	-2776(%rbp), %xmm6, %xmm1
	vfmadd231sd	-2768(%rbp), %xmm4, %xmm6
	vmovsd	-3552(%rbp), %xmm4
	vfmadd231sd	-2760(%rbp), %xmm4, %xmm1
	vfmadd132sd	-2752(%rbp), %xmm6, %xmm4
	jmp	.L1246
.L1359:
	vpermilpd	$0, -3560(%rbp), %xmm0
	vxorpd	%xmm6, %xmm6, %xmm6
	vpermilpd	$1, -2776(%rbp), %xmm8
	vpermilpd	$1, -2760(%rbp), %xmm7
	vfmadd132pd	%xmm0, %xmm6, %xmm8
	vfmadd132pd	-2776(%rbp), %xmm6, %xmm0
	vpermilpd	$3, -3560(%rbp), %xmm6
	vfmadd132pd	%xmm6, %xmm8, %xmm7
	vfmadd132pd	-2760(%rbp), %xmm0, %xmm6
	jmp	.L1220
.L1261:
	movl	-5160(%rbp), %r9d
	movq	-5152(%rbp), %rax
	movl	$4, %r12d
	leaq	_ZL3ORD(%rip), %r13
	vmovsd	.LC35(%rip), %xmm1
	vmovsd	.LC21(%rip), %xmm2
	movl	%r9d, -4920(%rbp)
	movq	-5176(%rbp), %r15
	movq	-5184(%rbp), %rbx
	vmovsd	%xmm0, (%rax)
.L1263:
	leaq	-4784(%rbp), %rdx
	xorl	%eax, %eax
	movl	$-1, %ecx
	.p2align 4
	.p2align 3
.L1265:
	vmovsd	(%rdx), %xmm0
	vcomisd	%xmm1, %xmm0
	jbe	.L1268
	cmpl	$-1, %ecx
	jne	.L1271
.L1349:
	leal	1(%rax), %esi
	cmpl	$47, %eax
	je	.L1286
	vmovsd	8(%rdx), %xmm0
	addq	$8, %rdx
	movl	%eax, %ecx
	movl	%esi, %eax
	vcomisd	%xmm1, %xmm0
	jbe	.L1268
.L1271:
	movslq	%ecx, %rsi
	vcomisd	-4784(%rbp,%rsi,8), %xmm0
	ja	.L1349
.L1268:
	addl	$1, %eax
	addq	$8, %rdx
	cmpl	$48, %eax
	jne	.L1265
.L1266:
	cmpl	$-1, %ecx
	je	.L1209
	movslq	%ecx, %r14
	leaq	(%r14,%r14,2), %rax
	salq	$4, %rax
	vcvttsd2siq	-2368(%rbp,%rax), %rdx
	vcvttsd2siq	-2360(%rbp,%rax), %rax
	addq	$32768, %rdx
	addq	$32768, %rax
	cmpq	$65535, %rax
	ja	.L1288
	cmpq	$65535, %rdx
	jbe	.L1366
.L1288:
	xorl	%esi, %esi
.L1272:
	leaq	(%r14,%r14,2), %rax
	salq	$4, %rax
	vcvttsd2siq	-2352(%rbp,%rax), %rdx
	vcvttsd2siq	-2344(%rbp,%rax), %rax
	addq	$32768, %rdx
	addq	$32768, %rax
	cmpq	$65535, %rax
	ja	.L1289
	cmpq	$65535, %rdx
	jbe	.L1367
.L1289:
	xorl	%esi, %esi
.L1273:
	leaq	(%r14,%r14,2), %rax
	salq	$4, %rax
	vcvttsd2siq	-2336(%rbp,%rax), %rdx
	vcvttsd2siq	-2328(%rbp,%rax), %rax
	addq	$32768, %rdx
	addq	$32768, %rax
	cmpq	$65535, %rax
	ja	.L1290
	cmpq	$65535, %rdx
	jbe	.L1368
.L1290:
	xorl	%esi, %esi
.L1274:
	movq	%r14, %rax
	salq	$4, %rax
	vmulsd	-4400(%rbp,%rax), %xmm2, %xmm0
	vroundsd	$12, %xmm0, %xmm0, %xmm0
	vcvttsd2siq	%xmm0, %rdx
	vmulsd	-4392(%rbp,%rax), %xmm2, %xmm0
	addq	$8388608, %rdx
	vroundsd	$12, %xmm0, %xmm0, %xmm0
	vcvttsd2siq	%xmm0, %rax
	addq	$8388608, %rax
	cmpq	$16777215, %rax
	ja	.L1291
	cmpq	$16777215, %rdx
	jbe	.L1369
.L1291:
	xorl	%esi, %esi
.L1275:
	sarl	$2, %ecx
	leaq	_ZL2PT(%rip), %rax
	xorl	%r8d, %r8d
	movslq	%ecx, %rcx
	salq	$4, %rcx
	addq	%r13, %rcx
	movl	(%rcx), %edx
	jmp	.L1278
	.p2align 5
	.p2align 4,,10
	.p2align 3
.L1276:
	addl	$1, %r8d
	addq	$16, %rax
	cmpl	$24, %r8d
	je	.L1370
.L1278:
	cmpl	%edx, (%rax)
	jne	.L1276
	movl	4(%rcx), %edi
	cmpl	%edi, 4(%rax)
	jne	.L1276
	movl	8(%rcx), %edi
	cmpl	%edi, 8(%rax)
	jne	.L1276
	movl	%r8d, (%r15)
	testl	%esi, %esi
	je	.L1281
.L1279:
	subq	$8, %rsp
	pushq	-5168(%rbp)
	movq	%rbx, %r9
	movq	-5144(%rbp), %rcx
	movq	-5136(%rbp), %rdx
	movl	-5156(%rbp), %esi
	movl	-5128(%rbp), %edi
	call	nx_chk64
	popq	%rdx
	popq	%rcx
	testl	%eax, %eax
	vmovsd	.LC35(%rip), %xmm1
	vmovsd	.LC21(%rip), %xmm2
	je	.L1281
	jmp	.L1208
	.p2align 4,,10
	.p2align 3
.L1369:
	movq	-5168(%rbp), %rdi
	movl	%edx, (%rdi)
	movl	%eax, 4(%rdi)
	jmp	.L1275
.L1366:
	movl	%edx, (%rbx)
	movl	-4920(%rbp), %esi
	movl	%eax, 4(%rbx)
	jmp	.L1272
.L1367:
	movl	%edx, 8(%rbx)
	movl	%eax, 12(%rbx)
	jmp	.L1273
.L1368:
	movl	%edx, 16(%rbx)
	movl	%eax, 20(%rbx)
	jmp	.L1274
.L1286:
	movl	%eax, %ecx
	jmp	.L1266
.L1365:
	call	__stack_chk_fail@PLT
	.cfi_endproc
.LFE5450:
	.size	nx_try64, .-nx_try64
	.section	.rodata
	.align 32
	.type	_ZL3ORD, @object
	.size	_ZL3ORD, 192
_ZL3ORD:
	.long	1
	.long	2
	.long	3
	.long	0
	.long	2
	.long	1
	.long	3
	.long	0
	.long	3
	.long	1
	.long	2
	.long	0
	.long	0
	.long	2
	.long	3
	.long	1
	.long	2
	.long	0
	.long	3
	.long	1
	.long	3
	.long	0
	.long	2
	.long	1
	.long	0
	.long	1
	.long	3
	.long	2
	.long	1
	.long	0
	.long	3
	.long	2
	.long	3
	.long	0
	.long	1
	.long	2
	.long	0
	.long	1
	.long	2
	.long	3
	.long	1
	.long	0
	.long	2
	.long	3
	.long	2
	.long	0
	.long	1
	.long	3
	.align 32
	.type	_ZL3PJ6, @object
	.size	_ZL3PJ6, 24
_ZL3PJ6:
	.long	1
	.long	2
	.long	3
	.long	2
	.long	3
	.long	3
	.align 32
	.type	_ZL3PI6, @object
	.size	_ZL3PI6, 24
_ZL3PI6:
	.long	0
	.long	0
	.long	0
	.long	1
	.long	1
	.long	2
	.align 32
	.type	_ZL2PT, @object
	.size	_ZL2PT, 384
_ZL2PT:
	.long	0
	.long	1
	.long	2
	.long	3
	.long	0
	.long	1
	.long	3
	.long	2
	.long	0
	.long	2
	.long	1
	.long	3
	.long	0
	.long	2
	.long	3
	.long	1
	.long	0
	.long	3
	.long	1
	.long	2
	.long	0
	.long	3
	.long	2
	.long	1
	.long	1
	.long	0
	.long	2
	.long	3
	.long	1
	.long	0
	.long	3
	.long	2
	.long	1
	.long	2
	.long	0
	.long	3
	.long	1
	.long	2
	.long	3
	.long	0
	.long	1
	.long	3
	.long	0
	.long	2
	.long	1
	.long	3
	.long	2
	.long	0
	.long	2
	.long	0
	.long	1
	.long	3
	.long	2
	.long	0
	.long	3
	.long	1
	.long	2
	.long	1
	.long	0
	.long	3
	.long	2
	.long	1
	.long	3
	.long	0
	.long	2
	.long	3
	.long	0
	.long	1
	.long	2
	.long	3
	.long	1
	.long	0
	.long	3
	.long	0
	.long	1
	.long	2
	.long	3
	.long	0
	.long	2
	.long	1
	.long	3
	.long	1
	.long	0
	.long	2
	.long	3
	.long	1
	.long	2
	.long	0
	.long	3
	.long	2
	.long	0
	.long	1
	.long	3
	.long	2
	.long	1
	.long	0
	.section	.rodata.cst8,"aM",@progbits,8
	.align 8
.LC1:
	.long	0
	.long	-1071513600
	.section	.rodata.cst16,"aM",@progbits,16
	.align 16
.LC2:
	.long	-1
	.long	2147483647
	.long	0
	.long	0
	.section	.rodata.cst8
	.align 8
.LC3:
	.long	0
	.long	1071644672
	.align 8
.LC5:
	.long	0
	.long	1074266112
	.align 8
.LC6:
	.long	0
	.long	1073741824
	.section	.rodata.cst16
	.align 16
.LC7:
	.long	0
	.long	-2147483648
	.long	0
	.long	0
	.section	.rodata.cst8
	.align 8
.LC11:
	.long	0
	.long	-1074790400
	.section	.rodata.cst16
	.align 16
.LC12:
	.long	0
	.long	1072693248
	.long	0
	.long	0
	.align 16
.LC13:
	.long	0
	.long	-2147483648
	.long	0
	.long	-2147483648
	.section	.rodata.cst8
	.align 8
.LC19:
	.long	0
	.long	-1067925504
	.align 8
.LC20:
	.long	0
	.long	1086275584
	.align 8
.LC24:
	.long	-2013235812
	.long	2117592124
	.align 8
.LC25:
	.long	0
	.long	1087373312
	.section	.rodata.cst16
	.align 16
.LC31:
	.long	0
	.long	1004535808
	.long	0
	.long	1004535808
	.align 16
.LC32:
	.long	0
	.long	-1073741824
	.long	0
	.long	-1073741824
	.align 16
.LC33:
	.long	0
	.long	1083179008
	.long	0
	.long	1083179008
	.align 16
.LC34:
	.long	0
	.long	1062207488
	.long	0
	.long	1062207488
	.section	.rodata.cst8
	.align 8
.LC35:
	.long	-1698910392
	.long	1048238066
	.local	_ZL3NXF
	.comm	_ZL3NXF,8,8
	.set	.LC8,.LC12
	.set	.LC21,.LC33
	.set	.LC22,.LC34
	.set	.LC23,.LC32
	.set	.LC29,.LC31
	.section	.note.GNU-stack,"",@progbits

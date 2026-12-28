	.file	"ptmc1_cfast_v2.c"
	.text
	.p2align 4
	.type	clr, @function
clr:
.LFB16:
	.cfi_startproc
	pushq	%r14
	.cfi_def_cfa_offset 16
	.cfi_offset 14, -16
	movl	$4, %r14d
	pushq	%r13
	.cfi_def_cfa_offset 24
	.cfi_offset 13, -24
	movq	%rdi, %r13
	pushq	%r12
	.cfi_def_cfa_offset 32
	.cfi_offset 12, -32
	pushq	%rbp
	.cfi_def_cfa_offset 40
	.cfi_offset 6, -40
	pushq	%rbx
	.cfi_def_cfa_offset 48
	.cfi_offset 3, -48
	shlx	%r14d, 4(%rdi), %r12d
	leaq	AccR@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movl	$196608, %ecx
	movslq	%r12d, %rdx
	xorl	%esi, %esi
	leaq	AccR@dtpoff(%rax), %rbp
	movq	%rax, %rbx
	movq	%rbp, %rdi
	call	__memset_chk@PLT
	movl	$131072, %ecx
	xorl	%esi, %esi
	leaq	65536+AccR@dtpoff(%rbx), %rdi
	shlx	%r14d, 4(%r13), %edx
	movslq	%edx, %rdx
	call	__memset_chk@PLT
	movl	$196608, %ecx
	xorl	%esi, %esi
	leaq	AccI@dtpoff(%rbx), %rdi
	shlx	%r14d, 4(%r13), %edx
	movslq	%edx, %rdx
	call	__memset_chk@PLT
	shlx	%r14d, 4(%r13), %edx
	leaq	65536+AccI@dtpoff(%rbx), %rdi
	movslq	%edx, %rdx
	movl	$131072, %ecx
	xorl	%esi, %esi
	call	__memset_chk@PLT
	movl	big_used@dtpoff(%rbx), %eax
	testl	%eax, %eax
	jne	.L6
	popq	%rbx
	.cfi_remember_state
	.cfi_def_cfa_offset 40
	popq	%rbp
	.cfi_def_cfa_offset 32
	popq	%r12
	.cfi_def_cfa_offset 24
	popq	%r13
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L6:
	.cfi_restore_state
	leaq	131072+AccR@dtpoff(%rbx), %rdi
	movl	$4, %eax
	movl	$65536, %ecx
	shlx	%eax, 4(%r13), %edx
	xorl	%esi, %esi
	movslq	%edx, %rdx
	call	__memset_chk@PLT
	movl	4(%r13), %edx
	movl	$65536, %ecx
	xorl	%esi, %esi
	leaq	131072+AccI@dtpoff(%rbx), %rdi
	sall	$4, %edx
	movslq	%edx, %rdx
	call	__memset_chk@PLT
	movl	$0, big_used@dtpoff(%rbx)
	popq	%rbx
	.cfi_def_cfa_offset 40
	popq	%rbp
	.cfi_def_cfa_offset 32
	popq	%r12
	.cfi_def_cfa_offset 24
	popq	%r13
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
.LFE16:
	.size	clr, .-clr
	.p2align 4
	.type	addp.isra.0, @function
addp.isra.0:
.LFB29:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$120, %rsp
	.cfi_def_cfa_offset 176
	movslq	(%rcx), %r13
	testl	%r13d, %r13d
	je	.L59
	movslq	(%r8), %r15
	testl	%r15d, %r15d
	je	.L59
	movl	13328(%rcx), %r10d
	movq	%rsi, %rbx
	movq	%rdx, %rbp
	movl	%r9d, %r11d
	testl	%r10d, %r10d
	jne	.L10
	movl	13328(%r8), %r9d
	testl	%r9d, %r9d
	je	.L61
.L10:
	movq	%rbx, 40(%rsp)
	movq	%rcx, %r12
	movl	%edi, %ebx
	movl	%r11d, 32(%rsp)
	movq	%r8, (%rsp)
	movq	%rbp, 48(%rsp)
	leaq	big_used@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movl	$1, big_used@dtpoff(%rax)
	testl	%r13d, %r13d
	jle	.L59
	movl	32(%rsp), %r9d
	movq	%r12, %rsi
	movq	%r12, %rax
	leaq	(%r12,%r13,2), %rcx
	leaq	0(,%r12,8), %rdi
	movq	(%rsp), %rdx
	subq	%rdi, %rsi
	testl	%r9d, %r9d
	movq	5136(%rsi,%r12,8), %r12
	movq	5144(%rsi,%rax,8), %r13
	jne	.L62
.L19:
	testl	%r15d, %r15d
	jle	.L20
	movslq	%ebx, %r8
	leaq	(%rdx,%r15,2), %rbx
	movq	%rsi, 96(%rsp)
	movq	%rdx, %r15
	movq	%rbx, 56(%rsp)
	leaq	0(,%rdx,8), %rdi
	movq	%r8, 72(%rsp)
	subq	%rdi, %r15
	movq	%rdx, 80(%rsp)
	movl	%r9d, 108(%rsp)
	movq	%rcx, 88(%rsp)
	movq	%rax, %rcx
	.p2align 4
	.p2align 3
.L21:
	movswq	4(%rcx), %rdi
	movq	%r12, 16(%rsp)
	movq	%r13, %r14
	movq	%r13, %rbx
	imulq	72(%rsp), %rdi
	movq	%rcx, 64(%rsp)
	xorl	%r13d, %r13d
	sarq	$63, %r14
	movq	%r13, 24(%rsp)
	movq	%r12, %r13
	movq	%rdi, 32(%rsp)
	movq	80(%rsp), %rdi
	.p2align 4
	.p2align 3
.L25:
	movq	5144(%r15,%rdi,8), %rdx
	movq	5136(%r15,%rdi,8), %rax
	xorl	%r11d, %r11d
	movswq	4(%rdi), %rcx
	addq	32(%rsp), %rcx
	movq	%rdx, %rsi
	movq	%rax, (%rsp)
	movq	%rdx, %rbp
	movq	40(%rsp), %rax
	xorl	%edx, %edx
	sarq	$63, %rbp
	movq	%rdx, 8(%rsp)
	movq	(%rsp), %rdx
	movswq	(%rax,%rcx,2), %rcx
	movq	16(%rsp), %rax
	mulx	%r13, %r8, %r9
	movq	24(%rsp), %rdx
	salq	$4, %rcx
	addq	48(%rsp), %rcx
	movq	%rax, %r12
	addq	%r8, (%rcx)
	movq	%rdx, %r8
	movq	%rax, %rdx
	movq	(%rsp), %rax
	adcq	%r11, 8(%rcx)
	imulq	%rbp, %r12
	xorl	%r11d, %r11d
	imulq	%rsi, %r8
	movq	%r9, %r10
	addq	%r8, %r12
	mulx	%rsi, %r8, %r9
	movq	8(%rsp), %rdx
	addq	%r9, %r12
	addq	%r10, %r8
	movq	%rdx, %r10
	movq	%r12, %r9
	adcq	%r11, %r9
	imulq	%rbx, %r10
	movq	%r14, %r11
	imulq	%rax, %r11
	mulq	%rbx
	addq	%r11, %r10
	addq	%rdx, %r10
	addq	%rax, %r8
	movq	%r14, %rax
	movq	%rbx, %rdx
	adcq	%r10, %r9
	addq	%r8, 65536(%rcx)
	adcq	%r9, 65544(%rcx)
	imulq	%rsi, %rax
	imulq	%rbx, %rbp
	addq	%rax, %rbp
	mulx	%rsi, %rax, %rdx
	addq	%rdx, %rbp
	addq	%rax, 131072(%rcx)
	adcq	%rbp, 131080(%rcx)
	addq	$2, %rdi
	cmpq	%rdi, 56(%rsp)
	jne	.L25
	movq	64(%rsp), %rcx
	addq	$2, %rcx
	cmpq	88(%rsp), %rcx
	je	.L59
	movq	96(%rsp), %rax
	movl	108(%rsp), %edx
	movq	5136(%rax,%rcx,8), %r12
	movq	5144(%rax,%rcx,8), %r13
	testl	%edx, %edx
	je	.L21
	negq	%r12
	adcq	$0, %r13
	negq	%r13
	jmp	.L21
.L22:
	addq	$4, %rax
	cmpq	%rcx, %rax
	je	.L59
.L20:
	leaq	2(%rax), %rdx
	cmpq	%rcx, %rdx
	je	.L59
	testl	%r9d, %r9d
	je	.L22
	movq	%rcx, %rsi
	subq	%rdx, %rsi
	andl	$2, %esi
	je	.L23
	leaq	4(%rax), %rdx
	cmpq	%rcx, %rdx
	je	.L59
.L23:
	addq	$4, %rdx
	cmpq	%rcx, %rdx
	jne	.L23
.L59:
	addq	$120, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%rbp
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	ret
.L62:
	.cfi_restore_state
	negq	%r12
	adcq	$0, %r13
	negq	%r13
	jmp	.L19
.L61:
	testl	%r13d, %r13d
	jle	.L59
	leaq	0(,%rcx,4), %rdx
	movq	%rcx, %rsi
	leaq	(%rcx,%r13,2), %rax
	movq	%rcx, %r10
	subq	%rdx, %rsi
	movq	%rsi, 16(%rsp)
	movq	1032(%rsi,%rcx,4), %r14
	testl	%r11d, %r11d
	jne	.L14
	testl	%r15d, %r15d
	jg	.L15
.L63:
	leaq	2(%r10), %rdx
	cmpq	%rax, %rdx
	je	.L59
	addq	$4, %r10
	cmpq	%rax, %r10
	je	.L59
	movq	16(%rsp), %rsi
	movq	1032(%rsi,%r10,4), %r14
	testl	%r15d, %r15d
	jg	.L15
	jmp	.L63
	.p2align 4,,10
	.p2align 3
.L12:
	leaq	2(%r10), %rdx
	cmpq	%rax, %rdx
	je	.L59
	addq	$4, %r10
	cmpq	%rax, %r10
	je	.L59
	movq	16(%rsp), %rsi
	movq	1032(%rsi,%r10,4), %r14
.L14:
	testl	%r15d, %r15d
	jle	.L12
	negq	%r14
.L15:
	movslq	%edi, %rdi
	movq	%r8, %r12
	leaq	(%r8,%r15,2), %r13
	movl	%r11d, %r9d
	movq	%rdi, 32(%rsp)
	leaq	0(,%r8,4), %rdx
	movq	%r8, %r15
	movq	%rax, %r8
	subq	%rdx, %r12
	.p2align 4
	.p2align 3
.L13:
	movswq	4(%r10), %r11
	imulq	32(%rsp), %r11
	movq	%r10, (%rsp)
	movq	%r15, %rcx
	movq	%r8, %r10
	.p2align 4
	.p2align 3
.L17:
	movswq	4(%rcx), %rsi
	movq	%r14, %rax
	imulq	1032(%r12,%rcx,4)
	xorl	%edi, %edi
	addq	%r11, %rsi
	movswq	(%rbx,%rsi,2), %r8
	salq	$4, %r8
	addq	%rbp, %r8
	addq	%rax, (%r8)
	movq	%rdx, %rax
	adcq	%rdi, 8(%r8)
	sarq	$63, %rdx
	addq	%rax, 65536(%r8)
	adcq	%rdx, 65544(%r8)
	addq	$2, %rcx
	cmpq	%r13, %rcx
	jne	.L17
	movq	%r10, %r8
	movq	(%rsp), %r10
	addq	$2, %r10
	cmpq	%r8, %r10
	je	.L59
	movq	16(%rsp), %rax
	movq	1032(%rax,%r10,4), %r14
	movq	%r14, %rax
	negq	%rax
	testl	%r9d, %r9d
	cmovne	%rax, %r14
	jmp	.L13
	.cfi_endproc
.LFE29:
	.size	addp.isra.0, .-addp.isra.0
	.p2align 4
	.type	cmul, @function
cmul:
.LFB21:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$120, %rsp
	.cfi_def_cfa_offset 176
	movl	(%rdi), %r15d
	movq	%rdi, 8(%rsp)
	movq	%rsi, 32(%rsp)
	movq	%rdx, 16(%rsp)
	movq	%rcx, 40(%rsp)
	movq	%r8, 48(%rsp)
	movq	%r9, 56(%rsp)
	testl	%r15d, %r15d
	jle	.L65
	movl	$0, (%rsp)
	xorl	%ebp, %ebp
	xorl	%ebx, %ebx
	movq	%rsi, %r14
	.p2align 4
	.p2align 3
.L69:
	movq	(%r14), %r12
	movq	8(%r14), %r13
	movq	%r12, %rax
	orq	%r13, %rax
	je	.L66
	movabsq	$4611686018427387903, %rax
	xorl	%edx, %edx
	movabsq	$9223372036854775806, %rsi
	addq	%r12, %rax
	adcq	%r13, %rdx
	xorl	%ecx, %ecx
	cmpq	%rax, %rsi
	sbbq	%rdx, %rcx
	jnc	.L67
	movq	$-1, %rax
	movabsq	$70368744177663, %rdx
	movq	$-2, %rdi
	movabsq	$140737488355327, %rsi
	addq	%r12, %rax
	adcq	%r13, %rdx
	cmpq	%rax, %rdi
	sbbq	%rdx, %rsi
	jc	.L74
	movl	$1, (%rsp)
.L67:
	leaq	ar.11@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movq	%rax, %rdx
	movslq	%ebx, %rax
	addl	$1, %ebx
	movw	%bp, 4+ar.11@dtpoff(%rdx,%rax,2)
	movq	%r12, 1032+ar.11@dtpoff(%rdx,%rax,8)
	salq	$4, %rax
	movq	%r12, 5136+ar.11@dtpoff(%rax,%rdx)
	movq	%r13, 5144+ar.11@dtpoff(%rax,%rdx)
.L66:
	addl	$1, %ebp
	addq	$16, %r14
	cmpl	%ebp, %r15d
	jne	.L69
	leaq	ar.11@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	xorl	%ebp, %ebp
	movl	%ebx, ar.11@dtpoff(%rax)
	movl	(%rsp), %ebx
	movl	$0, (%rsp)
	movl	%ebx, 13328+ar.11@dtpoff(%rax)
	movslq	%r15d, %rax
	movq	32(%rsp), %rbx
	salq	$4, %rax
	movq	%rax, 64(%rsp)
	leaq	(%rbx,%rax), %r14
	xorl	%ebx, %ebx
	.p2align 4
	.p2align 3
.L75:
	movq	(%r14), %r12
	movq	8(%r14), %r13
	movq	%r12, %rax
	orq	%r13, %rax
	je	.L72
	movabsq	$4611686018427387903, %rax
	xorl	%edx, %edx
	movabsq	$9223372036854775806, %rdi
	addq	%r12, %rax
	adcq	%r13, %rdx
	xorl	%ecx, %ecx
	cmpq	%rax, %rdi
	sbbq	%rdx, %rcx
	jnc	.L73
	movq	$-1, %rax
	movabsq	$70368744177663, %rdx
	movq	$-2, %rsi
	movabsq	$140737488355327, %rdi
	addq	%r12, %rax
	adcq	%r13, %rdx
	cmpq	%rax, %rsi
	sbbq	%rdx, %rdi
	jc	.L74
	movl	$1, (%rsp)
.L73:
	leaq	ar.11@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movq	%rax, %rdx
	movslq	%ebx, %rax
	addl	$1, %ebx
	movw	%bp, 4+ai.10@dtpoff(%rdx,%rax,2)
	movq	%r12, 1032+ai.10@dtpoff(%rdx,%rax,8)
	salq	$4, %rax
	movq	%r12, 5136+ai.10@dtpoff(%rax,%rdx)
	movq	%r13, 5144+ai.10@dtpoff(%rax,%rdx)
.L72:
	addl	$1, %ebp
	addq	$16, %r14
	cmpl	%ebp, %r15d
	jne	.L75
	leaq	ar.11@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	xorl	%ebp, %ebp
	movl	%ebx, ai.10@dtpoff(%rax)
	movl	(%rsp), %ebx
	movl	$0, (%rsp)
	movl	%ebx, 13328+ai.10@dtpoff(%rax)
	movq	16(%rsp), %rax
	xorl	%ebx, %ebx
	movq	%rax, %r14
	.p2align 4
	.p2align 3
.L78:
	movq	(%r14), %r12
	movq	8(%r14), %r13
	movq	%r12, %rax
	orq	%r13, %rax
	je	.L76
	movabsq	$4611686018427387903, %rax
	xorl	%edx, %edx
	movabsq	$9223372036854775806, %rcx
	addq	%r12, %rax
	adcq	%r13, %rdx
	xorl	%esi, %esi
	cmpq	%rax, %rcx
	sbbq	%rdx, %rsi
	jnc	.L77
	movq	$-1, %rax
	movabsq	$70368744177663, %rdx
	movq	$-2, %rdi
	movabsq	$140737488355327, %rcx
	addq	%r12, %rax
	adcq	%r13, %rdx
	cmpq	%rax, %rdi
	sbbq	%rdx, %rcx
	jc	.L74
	movl	$1, (%rsp)
.L77:
	leaq	ar.11@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movq	%rax, %rdx
	movslq	%ebx, %rax
	addl	$1, %ebx
	movw	%bp, 4+br.9@dtpoff(%rdx,%rax,2)
	movq	%r12, 1032+br.9@dtpoff(%rdx,%rax,8)
	salq	$4, %rax
	movq	%r12, 5136+br.9@dtpoff(%rax,%rdx)
	movq	%r13, 5144+br.9@dtpoff(%rax,%rdx)
.L76:
	addl	$1, %ebp
	addq	$16, %r14
	cmpl	%ebp, %r15d
	jne	.L78
	leaq	ar.11@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movl	(%rsp), %edi
	movl	$0, (%rsp)
	xorl	%ebp, %ebp
	movl	%edi, 13328+br.9@dtpoff(%rax)
	movl	%ebx, br.9@dtpoff(%rax)
	movq	16(%rsp), %rbx
	addq	64(%rsp), %rbx
	movq	%rbx, %r14
	xorl	%ebx, %ebx
	.p2align 4
	.p2align 3
.L81:
	movq	(%r14), %r12
	movq	8(%r14), %r13
	movq	%r12, %rax
	orq	%r13, %rax
	je	.L79
	movabsq	$4611686018427387903, %rax
	xorl	%edx, %edx
	movabsq	$9223372036854775806, %rdi
	addq	%r12, %rax
	adcq	%r13, %rdx
	xorl	%ecx, %ecx
	cmpq	%rax, %rdi
	sbbq	%rdx, %rcx
	jnc	.L80
	movq	$-1, %rax
	movq	$-2, %rdi
	movabsq	$70368744177663, %rdx
	addq	%r12, %rax
	adcq	%r13, %rdx
	cmpq	%rax, %rdi
	movabsq	$140737488355327, %rdi
	sbbq	%rdx, %rdi
	jc	.L74
	movl	$1, (%rsp)
.L80:
	leaq	ar.11@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movq	%rax, %rdx
	movslq	%ebx, %rax
	addl	$1, %ebx
	movw	%bp, 4+bi.8@dtpoff(%rdx,%rax,2)
	movq	%r12, 1032+bi.8@dtpoff(%rdx,%rax,8)
	salq	$4, %rax
	movq	%r12, 5136+bi.8@dtpoff(%rax,%rdx)
	movq	%r13, 5144+bi.8@dtpoff(%rax,%rdx)
.L79:
	addl	$1, %ebp
	addq	$16, %r14
	cmpl	%ebp, %r15d
	jne	.L81
	movl	%ebx, %r14d
.L71:
	leaq	ar.11@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movq	8(%rsp), %r12
	movq	%r12, %rdi
	movq	%rax, %rbx
	movl	%r14d, bi.8@dtpoff(%rax)
	movl	(%rsp), %eax
	leaq	AccR@dtpoff(%rbx), %r14
	movl	%eax, 13328+bi.8@dtpoff(%rbx)
	call	clr
	movq	16(%r12), %rbp
	xorl	%r9d, %r9d
	movq	%r14, %rdx
	leaq	br.9@dtpoff(%rbx), %r10
	leaq	ar.11@dtpoff(%rbx), %r11
	movl	(%r12), %edi
	movq	%r10, %r8
	movq	%r11, %rcx
	movq	%rbp, %rsi
	movq	%r10, 16(%rsp)
	movq	%r11, 32(%rsp)
	call	addp.isra.0
	movl	(%r12), %edi
	movq	%r14, %rdx
	movq	%rbp, %rsi
	leaq	ai.10@dtpoff(%rbx), %rax
	movl	$1, %r9d
	movq	%r12, 8(%rsp)
	leaq	bi.8@dtpoff(%rbx), %r8
	movq	%rax, %rcx
	movq	%rax, (%rsp)
	leaq	AccI@dtpoff(%rbx), %r12
	call	addp.isra.0
	movq	8(%rsp), %rax
	xorl	%r9d, %r9d
	movq	%r12, %rdx
	movq	32(%rsp), %rcx
	leaq	bi.8@dtpoff(%rbx), %r8
	movq	%rbp, %rsi
	movl	(%rax), %edi
	call	addp.isra.0
	movq	8(%rsp), %r13
	movq	%r12, %rdx
	xorl	%r9d, %r9d
	movq	16(%rsp), %r8
	movq	(%rsp), %rcx
	movq	%rbp, %rsi
	movl	0(%r13), %edi
	call	addp.isra.0
	movslq	4(%r13), %rdx
	testl	%edx, %edx
	jle	.L109
	movq	8(%rsp), %rax
	movl	big_used@dtpoff(%rbx), %ebx
	movq	24(%rax), %rbp
	testl	%ebx, %ebx
	jne	.L83
	leaq	0(%rbp,%rdx,2), %rax
	movq	%rbp, (%rsp)
	movq	%r14, %rbp
	movq	%rax, 96(%rsp)
	movl	%r15d, 108(%rsp)
	movq	%r12, 16(%rsp)
	jmp	.L95
.L85:
	movq	%rdi, 64(%rsp)
	movq	%r8, %r10
	xorl	%r11d, %r11d
	xorl	%ebx, %ebx
.L88:
	movq	(%rax), %r9
	addq	%r9, %r8
	addq	%r9, %r10
	adcq	$0, %r11
	movq	%r8, 32(%rsp)
	movq	%r11, %r10
	xorl	%r11d, %r11d
	addq	8(%rax), %rcx
	adcq	$0, %rbx
	addq	%r10, %rcx
	adcq	%r11, %rbx
	movq	%rcx, %r12
	xorl	%r9d, %r9d
	movq	64(%rsp), %rcx
	movq	%rbx, %r13
	xorl	%ebx, %ebx
	addq	16(%rax), %rcx
	adcq	$0, %rbx
	addq	%r13, %rcx
	movq	%rcx, 80(%rsp)
	movq	24(%rax), %rcx
	adcq	%r9, %rbx
	movq	%rbx, 88(%rsp)
	addq	%rbx, %rcx
	movq	%rcx, 72(%rsp)
	testl	%r14d, %r14d
	js	.L89
	movq	8(%rsp), %rbx
	movl	$64, %r8d
	salq	$4, %rdx
	movl	8(%rbx), %ecx
	subl	%ecx, %r8d
	shrx	%rcx, %rsi, %r9
	shrx	%rcx, %r15, %r15
	shlx	%r8, %rdi, %rdi
	orq	%rdi, %r9
	movq	40(%rsp), %rdi
	shlx	%r8, %rsi, %rsi
	orq	%r15, %rsi
	movq	%rsi, (%rdi,%rdx)
	movq	%r9, 8(%rdi,%rdx)
.L89:
	movq	16(%rsp), %rdx
	xorl	%ebx, %ebx
	movq	8(%rdx), %rdi
	movq	(%rdx), %rsi
	movq	%rdi, %rcx
	addq	65536(%rdx), %rcx
	movq	%rsi, %r11
	adcq	65544(%rdx), %rbx
	movq	%rbx, %r10
	movq	%rcx, %rdx
	testq	%rbx, %rbx
	js	.L134
	movq	32(%rsp), %r9
	movq	%r10, 64(%rsp)
	xorl	%ebx, %ebx
	xorl	%edi, %edi
	movq	%rcx, %r8
	leaq	(%rsi,%r9), %r15
	movq	%rbx, %r9
.L93:
	addq	32(%rsp), %rsi
	movq	%r12, %rcx
	movq	%r15, (%rax)
	adcq	$0, %rdi
	xorl	%ebx, %ebx
	movq	%rdi, %rsi
	xorl	%edi, %edi
	addq	%r8, %rcx
	adcq	%r9, %rbx
	addq	%rsi, %rcx
	movq	80(%rsp), %rsi
	adcq	%rdi, %rbx
	movq	%rcx, 8(%rax)
	xorl	%edi, %edi
	movq	%rbx, %rcx
	xorl	%ebx, %ebx
	addq	64(%rsp), %rsi
	adcq	$0, %rdi
	addq	%rcx, %rsi
	adcq	%rbx, %rdi
	movq	72(%rsp), %rbx
	movq	%rsi, 16(%rax)
	leaq	(%rbx,%rdi), %rcx
	movq	%rcx, 24(%rax)
	testl	%r14d, %r14d
	js	.L94
	movq	8(%rsp), %rax
	movl	$64, %esi
	movl	8(%rax), %ecx
	movl	108(%rsp), %eax
	subl	%ecx, %esi
	addl	%r14d, %eax
	shrx	%rcx, %rdx, %rdi
	shrx	%rcx, %r11, %r11
	shlx	%rsi, %r10, %r10
	shlx	%rsi, %rdx, %rdx
	cltq
	orq	%r10, %rdi
	movq	40(%rsp), %rsi
	salq	$4, %rax
	orq	%r11, %rdx
	movq	%rdx, (%rsi,%rax)
	movq	%rdi, 8(%rsi,%rax)
.L94:
	addq	$2, (%rsp)
	addq	$16, %rbp
	movq	(%rsp), %rax
	addq	$16, 16(%rsp)
	cmpq	96(%rsp), %rax
	je	.L109
.L95:
	movq	(%rsp), %rax
	movq	8(%rbp), %r9
	xorl	%ebx, %ebx
	movq	0(%rbp), %r8
	movswq	(%rax), %r14
	movq	%r9, %rcx
	addq	65536(%rbp), %rcx
	adcq	65544(%rbp), %rbx
	movq	56(%rsp), %rax
	movq	%r8, %r15
	movq	%rcx, %rsi
	testl	%r14d, %r14d
	movq	%r14, %rdx
	cmovns	48(%rsp), %rax
	movq	%rbx, %rdi
	testq	%rbx, %rbx
	jns	.L85
	notq	%rbx
	movq	%rbx, 64(%rsp)
	testq	%r8, %r8
	jne	.L86
	testq	%rcx, %rcx
	jne	.L87
	movq	%rdi, %rbx
	xorl	%r8d, %r8d
	xorl	%ecx, %ecx
	xorl	%r10d, %r10d
	negq	%rbx
	xorl	%r11d, %r11d
	movq	%rbx, 64(%rsp)
	xorl	%ebx, %ebx
	jmp	.L88
	.p2align 4,,10
	.p2align 3
.L74:
	movl	$1, %eax
.L64:
	addq	$120, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%rbp
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	ret
.L109:
	.cfi_restore_state
	xorl	%eax, %eax
	jmp	.L64
.L65:
	leaq	ar.11@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	xorl	%r14d, %r14d
	movl	$0, (%rsp)
	movl	$0, ar.11@dtpoff(%rax)
	movl	$0, 13328+ar.11@dtpoff(%rax)
	movl	$0, ai.10@dtpoff(%rax)
	movl	$0, 13328+ai.10@dtpoff(%rax)
	movl	$0, br.9@dtpoff(%rax)
	movl	$0, 13328+br.9@dtpoff(%rax)
	jmp	.L71
.L83:
	leaq	0(%rbp,%rdx,2), %rax
	movl	%r15d, 96(%rsp)
	movq	%r14, %r13
	movq	%rax, 80(%rsp)
	movq	%rbp, (%rsp)
	jmp	.L108
.L135:
	movq	%rbx, 16(%rsp)
	movq	%rsi, %r8
	xorl	%r9d, %r9d
	xorl	%edx, %edx
.L99:
	movq	(%rcx), %rdi
	addq	%rdi, %rsi
	addq	%rdi, %r8
	adcq	$0, %r9
	movq	%rsi, 32(%rsp)
	movq	%r9, %r8
	xorl	%r9d, %r9d
	addq	8(%rcx), %rax
	adcq	$0, %rdx
	addq	%r8, %rax
	adcq	%r9, %rdx
	movq	%rax, %r14
	xorl	%edi, %edi
	movq	16(%rsp), %rax
	movq	%rdx, %r15
	xorl	%edx, %edx
	addq	16(%rcx), %rax
	adcq	$0, %rdx
	addq	%r15, %rax
	movq	%rax, 16(%rsp)
	movq	24(%rcx), %rax
	adcq	%rdi, %rdx
	movq	%rdx, 24(%rsp)
	addq	%rdx, %rax
	movq	%rax, 64(%rsp)
	testl	%ebp, %ebp
	js	.L102
	movq	8(%rsp), %rax
	movl	$64, %edx
	movq	40(%rsp), %rdi
	salq	$4, %r10
	movl	8(%rax), %eax
	subl	%eax, %edx
	shrx	%rax, %r11, %rsi
	shrx	%rax, 72(%rsp), %rax
	shlx	%rdx, %rbx, %rbx
	shlx	%rdx, %r11, %r11
	orq	%rsi, %rbx
	orq	%r11, %rax
	movq	%rax, (%rdi,%r10)
	movq	%rbx, 8(%rdi,%r10)
.L102:
	movq	8(%r12), %rdx
	xorl	%r9d, %r9d
	movq	(%r12), %rax
	movq	%rdx, %r8
	addq	65536(%r12), %r8
	movq	%rax, %r10
	adcq	65544(%r12), %r9
	movq	%r9, %rsi
	addq	131072(%r12), %rsi
	movq	%r8, %r11
	movq	%rsi, %rbx
	js	.L103
	movq	32(%rsp), %rsi
	movq	%rbx, 72(%rsp)
	xorl	%edx, %edx
	xorl	%r9d, %r9d
	addq	%rax, %rsi
.L104:
	addq	32(%rsp), %rax
	movq	%rsi, (%rcx)
	movq	%r14, %rsi
	adcq	$0, %rdx
	xorl	%edi, %edi
	movq	%rdx, %rax
	xorl	%edx, %edx
	addq	%r8, %rsi
	adcq	%r9, %rdi
	addq	%rax, %rsi
	movq	16(%rsp), %rax
	adcq	%rdx, %rdi
	movq	%rsi, 8(%rcx)
	xorl	%edx, %edx
	movq	%rdi, %rsi
	xorl	%edi, %edi
	addq	72(%rsp), %rax
	adcq	$0, %rdx
	addq	%rsi, %rax
	adcq	%rdi, %rdx
	movq	64(%rsp), %rdi
	movq	%rax, 16(%rcx)
	leaq	(%rdi,%rdx), %rax
	movq	%rax, 24(%rcx)
	testl	%ebp, %ebp
	js	.L107
	movq	8(%rsp), %rax
	movl	$64, %ecx
	movl	8(%rax), %edx
	movl	96(%rsp), %eax
	subl	%edx, %ecx
	addl	%ebp, %eax
	shrx	%rdx, %r11, %rsi
	shrx	%rdx, %r10, %r10
	shlx	%rcx, %rbx, %rbx
	shlx	%rcx, %r11, %r11
	cltq
	orq	%rsi, %rbx
	movq	40(%rsp), %rcx
	salq	$4, %rax
	orq	%r11, %r10
	movq	%r10, (%rcx,%rax)
	movq	%rbx, 8(%rcx,%rax)
.L107:
	addq	$2, (%rsp)
	movq	80(%rsp), %rsi
	addq	$16, %r13
	addq	$16, %r12
	cmpq	%rsi, (%rsp)
	je	.L109
.L108:
	movq	(%rsp), %rax
	movq	8(%r13), %rdi
	xorl	%edx, %edx
	movq	0(%r13), %rsi
	movq	48(%rsp), %rcx
	movswq	(%rax), %rbp
	movq	%rdi, %rax
	addq	65536(%r13), %rax
	adcq	65544(%r13), %rdx
	movq	%rsi, 72(%rsp)
	movq	%rax, %r11
	testl	%ebp, %ebp
	movq	%rbp, %r10
	cmovs	56(%rsp), %rcx
	movq	%rdx, %rbx
	addq	131072(%r13), %rbx
	jns	.L135
	movq	%rbx, %rax
	notq	%rax
	movq	%rax, 16(%rsp)
	movq	72(%rsp), %rax
	testq	%rax, %rax
	je	.L100
	negq	%rax
	xorl	%r9d, %r9d
	xorl	%edx, %edx
	movq	%rax, %rsi
	movq	%rax, %r8
	movq	%r11, %rax
	notq	%rax
	jmp	.L99
.L134:
	movq	%rbx, %rcx
	notq	%rcx
	movq	%rcx, 64(%rsp)
	testq	%rsi, %rsi
	jne	.L91
	testq	%rdx, %rdx
	jne	.L92
	negq	%rbx
	movq	32(%rsp), %r15
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	movq	%rbx, 64(%rsp)
	xorl	%esi, %esi
	xorl	%edi, %edi
	jmp	.L93
.L103:
	movq	%rsi, %rax
	notq	%rax
	movq	%rax, 72(%rsp)
	testq	%r10, %r10
	je	.L105
	movq	32(%rsp), %rsi
	movq	%r10, %rax
	xorl	%edx, %edx
	notq	%r8
	negq	%rax
	xorl	%r9d, %r9d
	subq	%r10, %rsi
	jmp	.L104
.L100:
	testq	%r11, %r11
	je	.L101
	movq	%r11, %rax
	xorl	%edx, %edx
	xorl	%esi, %esi
	xorl	%r8d, %r8d
	negq	%rax
	xorl	%r9d, %r9d
	jmp	.L99
.L105:
	testq	%r8, %r8
	je	.L106
	movq	32(%rsp), %rsi
	negq	%r8
	xorl	%r9d, %r9d
	xorl	%eax, %eax
	xorl	%edx, %edx
	jmp	.L104
.L86:
	negq	%r8
	xorl	%r11d, %r11d
	notq	%rcx
	xorl	%ebx, %ebx
	movq	%r8, %r10
	jmp	.L88
.L91:
	movq	32(%rsp), %r15
	movq	%rdx, %rcx
	negq	%rsi
	xorl	%edi, %edi
	notq	%rcx
	xorl	%r9d, %r9d
	subq	%r11, %r15
	movq	%rcx, %r8
	jmp	.L93
.L101:
	movq	%rbx, %rax
	xorl	%esi, %esi
	xorl	%edx, %edx
	xorl	%r8d, %r8d
	negq	%rax
	xorl	%r9d, %r9d
	movq	%rax, 16(%rsp)
	xorl	%eax, %eax
	jmp	.L99
.L92:
	movq	%rdx, %rcx
	movq	32(%rsp), %r15
	xorl	%r9d, %r9d
	xorl	%esi, %esi
	negq	%rcx
	xorl	%edi, %edi
	movq	%rcx, %r8
	jmp	.L93
.L87:
	negq	%rcx
	xorl	%ebx, %ebx
	xorl	%r8d, %r8d
	xorl	%r10d, %r10d
	xorl	%r11d, %r11d
	jmp	.L88
.L106:
	movq	%rsi, %rax
	xorl	%r8d, %r8d
	movq	32(%rsp), %rsi
	xorl	%r9d, %r9d
	negq	%rax
	xorl	%edx, %edx
	movq	%rax, 72(%rsp)
	xorl	%eax, %eax
	jmp	.L104
	.cfi_endproc
.LFE21:
	.size	cmul, .-cmul
	.p2align 4
	.globl	cf_eval
	.type	cf_eval, @function
cf_eval:
.LFB23:
	.cfi_startproc
	endbr64
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$264, %rsp
	.cfi_def_cfa_offset 320
	movq	320(%rsp), %rax
	movl	%edi, 132(%rsp)
	movq	344(%rsp), %r15
	movq	%rax, 16(%rsp)
	movq	328(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	336(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	352(%rsp), %rax
	movq	%rax, 136(%rsp)
	movq	360(%rsp), %rax
	movq	%rax, 176(%rsp)
	movq	368(%rsp), %rax
	movq	%rax, 152(%rsp)
	movq	376(%rsp), %rax
	movq	%rax, 144(%rsp)
	movq	384(%rsp), %rax
	movq	%rax, 72(%rsp)
	movq	392(%rsp), %r12
	movq	%fs:40, %r13
	movq	%r13, 248(%rsp)
	movq	408(%rsp), %r13
	movq	400(%rsp), %rbp
	movl	$0, 220(%rsp)
	movl	%edi, 208(%rsp)
	movl	%esi, 212(%rsp)
	movl	%r8d, 216(%rsp)
	movq	%rdx, 224(%rsp)
	movq	%rcx, 232(%rsp)
	cmpl	$512, %edi
	jg	.L183
	cmpl	$4096, %esi
	jg	.L183
	movl	%edi, %eax
	movl	%r9d, %r14d
	movl	%r8d, 44(%rsp)
	sall	$5, %eax
	movslq	%eax, %rbx
	movq	%rbx, 8(%rsp)
	leaq	zero.7@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movl	$16384, %ecx
	movq	%rbx, %rdx
	xorl	%esi, %esi
	leaq	zero.7@dtpoff(%rax), %rdi
	call	__memset_chk@PLT
	movslq	%r14d, %rax
	xorl	%esi, %esi
	movq	%r12, %rdi
	movq	%rax, %rbx
	movq	%rax, 80(%rsp)
	salq	$5, %rbx
	movq	%rbx, %rdx
	call	memset@PLT
	xorl	%esi, %esi
	movq	%rbx, %rdx
	movq	%rbp, %rdi
	call	memset@PLT
	xorl	%esi, %esi
	movq	%rbx, %rdx
	movq	%r13, %rdi
	call	memset@PLT
	testl	%r14d, %r14d
	jle	.L179
	movzbl	44(%rsp), %ecx
	xorl	%edx, %edx
	xorl	%r14d, %r14d
	movq	%r12, 56(%rsp)
	movl	132(%rsp), %eax
	movq	%r15, 64(%rsp)
	movq	%r13, %r15
	movq	%rbp, 48(%rsp)
	leal	(%rax,%rax), %ebx
	movl	$1, %eax
	shldq	%cl, %rax, %rdx
	testb	$64, %cl
	shlx	%rcx, %rax, %rax
	movl	%ebx, 128(%rsp)
	cmovne	%rax, %rdx
	cmovne	%r14, %rax
	movq	72(%rsp), %r14
	xorl	%ebp, %ebp
	movq	%rax, 112(%rsp)
	leal	-1(%rbx), %eax
	movq	%rax, 104(%rsp)
	salq	$4, %rax
	movq	%rdx, 120(%rsp)
	movq	%rax, 88(%rsp)
.L178:
	movq	24(%rsp), %rax
	movl	%ebp, 44(%rsp)
	movl	(%rax,%rbp,4), %ecx
	movq	32(%rsp), %rax
	movslq	(%rax,%rbp,4), %r13
	movq	16(%rsp), %rax
	movl	(%rax,%rbp,4), %r12d
	testl	%ecx, %ecx
	js	.L139
	cmpl	$3, %r12d
	jle	.L184
	movslq	%ecx, %rbx
	imulq	8(%rsp), %rbx
	addq	72(%rsp), %rbx
	testl	%r13d, %r13d
	js	.L211
.L141:
	movslq	%r13d, %rdx
	imulq	8(%rsp), %rdx
	addq	72(%rsp), %rdx
.L140:
	cmpl	$10, %r12d
	ja	.L210
	leaq	.L145(%rip), %rdi
	movslq	(%rdi,%r12,4), %rax
	addq	%rdi, %rax
	notrack jmp	*%rax
	.section	.rodata
	.align 4
	.align 4
.L145:
	.long	.L155-.L145
	.long	.L154-.L145
	.long	.L153-.L145
	.long	.L152-.L145
	.long	.L151-.L145
	.long	.L150-.L145
	.long	.L149-.L145
	.long	.L148-.L145
	.long	.L147-.L145
	.long	.L146-.L145
	.long	.L144-.L145
	.text
	.p2align 4,,10
	.p2align 3
.L139:
	testl	%r13d, %r13d
	js	.L142
	cmpl	$3, %r12d
	jle	.L142
	movl	%ecx, 96(%rsp)
	leaq	zero.7@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movl	96(%rsp), %ecx
	leaq	zero.7@dtpoff(%rax), %rbx
	jmp	.L141
	.p2align 4,,10
	.p2align 3
.L184:
	movl	%ecx, 96(%rsp)
	leaq	zero.7@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movl	96(%rsp), %ecx
	leaq	zero.7@dtpoff(%rax), %rbx
	movq	%rbx, %rdx
	jmp	.L140
	.p2align 4,,10
	.p2align 3
.L142:
	cmpl	$10, %r12d
	ja	.L210
	leaq	.L181(%rip), %rbx
	movslq	(%rbx,%r12,4), %rax
	addq	%rbx, %rax
	notrack jmp	*%rax
	.section	.rodata
	.align 4
	.align 4
.L181:
	.long	.L155-.L181
	.long	.L186-.L181
	.long	.L153-.L181
	.long	.L152-.L181
	.long	.L187-.L181
	.long	.L188-.L181
	.long	.L189-.L181
	.long	.L190-.L181
	.long	.L191-.L181
	.long	.L192-.L181
	.long	.L193-.L181
	.text
	.p2align 4,,10
	.p2align 3
.L189:
	leaq	zero.7@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	leaq	zero.7@dtpoff(%rax), %rbx
.L149:
	movq	104(%rsp), %rax
	movl	128(%rsp), %r11d
	movq	%rbx, %rsi
	leaq	1(%rax), %rdx
	xorl	%eax, %eax
	salq	$4, %rdx
	testl	%r11d, %r11d
	jle	.L157
	.p2align 5
	.p2align 4
	.p2align 3
.L166:
	movq	(%rsi,%rax), %rcx
	xorl	%ebx, %ebx
	negq	%rcx
	sbbq	8(%rsi,%rax), %rbx
	movq	%rbx, 8(%r14,%rax)
	movq	%rcx, (%r14,%rax)
	addq	$16, %rax
	cmpq	%rdx, %rax
	jne	.L166
.L180:
	movq	88(%rsp), %rax
	movq	$-2, %rdx
	leaq	16(%r14,%rax), %rsi
	movq	%r14, %rax
	jmp	.L177
	.p2align 6
	.p2align 4,,10
	.p2align 3
.L176:
	addq	$16, %rax
	cmpq	%rax, %rsi
	je	.L157
.L177:
	movq	$-1, %rcx
	addq	(%rax), %rcx
	movabsq	$70368744177663, %rbx
	movabsq	$140737488355327, %rdi
	adcq	8(%rax), %rbx
	cmpq	%rcx, %rdx
	sbbq	%rbx, %rdi
	jnc	.L176
.L210:
	movl	44(%rsp), %eax
	addl	$1, %eax
.L136:
	movq	248(%rsp), %rdx
	subq	%fs:40, %rdx
	jne	.L212
	addq	$264, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%rbp
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L211:
	.cfi_restore_state
	movl	%ecx, 96(%rsp)
	leaq	zero.7@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movl	96(%rsp), %ecx
	leaq	zero.7@dtpoff(%rax), %rdx
	jmp	.L140
	.p2align 4,,10
	.p2align 3
.L192:
	leaq	zero.7@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	leaq	zero.7@dtpoff(%rax), %rbx
.L146:
	imulq	8(%rsp), %r13
	movq	144(%rsp), %rax
	addq	%r13, %rax
	movq	%rax, 96(%rsp)
	leaq	zero.7@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movq	48(%rsp), %r9
	movq	%rbx, %rsi
	movq	56(%rsp), %r8
	movq	96(%rsp), %rdx
	leaq	208(%rsp), %rdi
	leaq	tmp.6@dtpoff(%rax), %rcx
	movq	%rax, %r13
	call	cmul
	testl	%eax, %eax
	jne	.L210
	movl	128(%rsp), %ecx
	movq	112(%rsp), %rax
	movq	120(%rsp), %rdx
	subq	tmp.6@dtpoff(%r13), %rax
	sbbq	8+tmp.6@dtpoff(%r13), %rdx
	movq	%rax, tmp.6@dtpoff(%r13)
	movq	%rdx, 8+tmp.6@dtpoff(%r13)
	testl	%ecx, %ecx
	jle	.L157
	movq	88(%rsp), %rbx
	leaq	tmp.6@dtpoff(%r13), %rcx
	movq	%r15, 184(%rsp)
	movq	(%r15), %r10
	movq	8(%r15), %r9
	leaq	16(%rbx,%rcx), %r11
	movq	16(%r15), %r8
	movq	%r14, %rbx
	jmp	.L173
	.p2align 4,,10
	.p2align 3
.L213:
	movq	(%rcx), %rax
	movq	8(%rcx), %rdx
.L173:
	movq	%rax, %rdi
	movq	%rdx, %rsi
	negq	%rdi
	adcq	$0, %rsi
	negq	%rsi
	cmovs	%rax, %rdi
	movq	%rdx, %rax
	cmovns	%rsi, %rax
	xorl	%r13d, %r13d
	movq	%rdi, %r12
	movq	%rdi, %r14
	addq	%r10, %r12
	movq	%rax, %r15
	adcq	$0, %r13
	xorl	%edx, %edx
	xorl	%edi, %edi
	movq	%r12, %r10
	addq	%r13, %rax
	adcq	%rdi, %rdx
	addq	%r9, %rax
	adcq	$0, %rdx
	movq	%rax, %r9
	movq	%rdx, %rsi
	addq	%r8, %rsi
	addq	$16, %rcx
	movq	%rsi, %r8
	cmpq	%r11, %rcx
	jne	.L213
	movq	%r15, 200(%rsp)
	movq	8(%rsp), %rdx
	movq	%rbx, %rdi
	movq	184(%rsp), %r15
	movq	%r14, 192(%rsp)
	movq	%rbx, %r14
	movq	%rsi, 16(%r15)
	movq	96(%rsp), %rsi
	movq	%r12, (%r15)
	movq	%rax, 8(%r15)
	call	memcpy@PLT
	movq	16(%rsp), %rax
	movl	(%rax,%rbp,4), %eax
.L174:
	cmpl	$3, %eax
	jg	.L180
	.p2align 4
	.p2align 3
.L157:
	addq	$16, 64(%rsp)
	addq	$1, %rbp
	addq	8(%rsp), %r14
	addq	$32, %r15
	addq	$32, 56(%rsp)
	addq	$32, 48(%rsp)
	cmpq	%rbp, 80(%rsp)
	jne	.L178
.L179:
	xorl	%eax, %eax
	jmp	.L136
	.p2align 4,,10
	.p2align 3
.L191:
	leaq	zero.7@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	leaq	zero.7@dtpoff(%rax), %rbx
.L147:
	movq	64(%rsp), %rax
	movl	$65536, %ecx
	movq	(%rax), %rsi
	movq	8(%rax), %rdi
	movq	%rsi, %rax
	movq	%rdi, %rdx
	addq	$32768, %rax
	movq	%rax, %r11
	adcq	$0, %rdx
	xorl	%eax, %eax
	cmpq	%r11, %rcx
	sbbq	%rdx, %rax
	jc	.L210
	movq	104(%rsp), %rax
	movl	128(%rsp), %r8d
	xorl	%ecx, %ecx
	leaq	1(%rax), %r9
	salq	$4, %r9
	movq	%r9, %r10
	testl	%r8d, %r8d
	jle	.L157
	.p2align 6
	.p2align 4
	.p2align 3
.L170:
	movq	(%rbx,%rcx), %r8
	movq	8(%rbx,%rcx), %rax
	movq	%r8, %rdx
	imulq	%rsi, %rax
	imulq	%rdi, %rdx
	addq	%rdx, %rax
	movq	%r8, %rdx
	mulx	%rsi, %r8, %r9
	addq	%r9, %rax
	movq	%r8, (%r14,%rcx)
	movq	%rax, 8(%r14,%rcx)
	addq	$16, %rcx
	cmpq	%r10, %rcx
	jne	.L170
	jmp	.L180
	.p2align 4,,10
	.p2align 3
.L190:
	leaq	zero.7@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	leaq	zero.7@dtpoff(%rax), %rbx
	movq	%rbx, %rdx
.L148:
	movq	48(%rsp), %r9
	movq	56(%rsp), %r8
	movq	%r14, %rcx
	movq	%rbx, %rsi
	leaq	208(%rsp), %rdi
	call	cmul
	testl	%eax, %eax
	jne	.L210
	movq	16(%rsp), %rax
	movl	(%rax,%rbp,4), %eax
	.p2align 4
	.p2align 3
.L161:
	cmpl	$3, %eax
	jle	.L157
	movl	128(%rsp), %eax
	testl	%eax, %eax
	jle	.L157
	jmp	.L180
	.p2align 4,,10
	.p2align 3
.L188:
	leaq	zero.7@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	leaq	zero.7@dtpoff(%rax), %rbx
	movq	%rbx, %rdx
.L150:
	movq	104(%rsp), %rax
	movl	128(%rsp), %r10d
	leaq	1(%rax), %rcx
	xorl	%eax, %eax
	salq	$4, %rcx
	testl	%r10d, %r10d
	jle	.L157
	.p2align 6
	.p2align 4
	.p2align 3
.L165:
	movq	(%rbx,%rax), %rsi
	movq	8(%rbx,%rax), %rdi
	subq	(%rdx,%rax), %rsi
	sbbq	8(%rdx,%rax), %rdi
	movq	%rdi, 8(%r14,%rax)
	movq	%rsi, (%r14,%rax)
	addq	$16, %rax
	cmpq	%rcx, %rax
	jne	.L165
	jmp	.L180
	.p2align 4,,10
	.p2align 3
.L187:
	leaq	zero.7@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	leaq	zero.7@dtpoff(%rax), %rbx
	movq	%rbx, %rdx
.L151:
	movq	104(%rsp), %rax
	movl	128(%rsp), %r9d
	leaq	1(%rax), %rcx
	xorl	%eax, %eax
	salq	$4, %rcx
	testl	%r9d, %r9d
	jle	.L157
	.p2align 6
	.p2align 4
	.p2align 3
.L163:
	movq	(%rdx,%rax), %rsi
	movq	8(%rdx,%rax), %rdi
	addq	(%rbx,%rax), %rsi
	adcq	8(%rbx,%rax), %rdi
	movq	%rdi, 8(%r14,%rax)
	movq	%rsi, (%r14,%rax)
	addq	$16, %rax
	cmpq	%rcx, %rax
	jne	.L163
	jmp	.L180
	.p2align 4,,10
	.p2align 3
.L152:
	movq	8(%rsp), %rdx
	xorl	%esi, %esi
	movq	%r14, %rdi
	call	memset@PLT
	movq	24(%rsp), %rax
	vmovdqa	112(%rsp), %xmm1
	movslq	(%rax,%rbp,4), %rax
	salq	$4, %rax
	vmovdqa	%xmm1, (%r14,%rax)
	movq	16(%rsp), %rax
	movl	(%rax,%rbp,4), %eax
	jmp	.L161
	.p2align 4,,10
	.p2align 3
.L153:
	movq	8(%rsp), %rdx
	xorl	%esi, %esi
	movq	%r14, %rdi
	call	memset@PLT
	movq	64(%rsp), %rax
	movq	136(%rsp), %rbx
	vmovdqa	(%rax), %xmm0
	movq	%rbp, %rax
	salq	$4, %rax
	vmovdqa	%xmm0, (%r14)
	vmovdqa	(%rbx,%rax), %xmm0
	movslq	132(%rsp), %rax
	salq	$4, %rax
	vmovdqa	%xmm0, (%r14,%rax)
	movq	16(%rsp), %rax
	movl	(%rax,%rbp,4), %eax
	jmp	.L161
	.p2align 4,,10
	.p2align 3
.L155:
	movq	8(%rsp), %rdx
	xorl	%esi, %esi
	movq	%r14, %rdi
	call	memset@PLT
	movq	16(%rsp), %rax
	movl	(%rax,%rbp,4), %eax
	jmp	.L161
	.p2align 4,,10
	.p2align 3
.L193:
	leaq	zero.7@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	leaq	zero.7@dtpoff(%rax), %rbx
.L144:
	movl	128(%rsp), %ecx
	testl	%ecx, %ecx
	jle	.L157
	movq	88(%rsp), %rax
	movq	(%r15), %r10
	movq	%rbx, 96(%rsp)
	movq	%rbx, %rcx
	movq	8(%r15), %r9
	movq	16(%r15), %r8
	movq	%r15, 184(%rsp)
	leaq	16(%rbx,%rax), %r11
	movq	%r14, %rbx
	.p2align 4
	.p2align 3
.L175:
	movq	(%rcx), %rdx
	movq	8(%rcx), %rsi
	movq	%rdx, %rdi
	movq	%rsi, %rax
	negq	%rdi
	adcq	$0, %rax
	negq	%rax
	cmovns	%rdi, %rdx
	cmovns	%rax, %rsi
	xorl	%r13d, %r13d
	movq	%rdx, %r12
	movq	%rdx, %r14
	movq	%rsi, %r15
	addq	%r10, %r12
	adcq	$0, %r13
	xorl	%edx, %edx
	xorl	%edi, %edi
	movq	%r12, %r10
	movq	%r13, %rax
	addq	%rsi, %rax
	adcq	%rdi, %rdx
	addq	%r9, %rax
	adcq	$0, %rdx
	movq	%rax, %r9
	movq	%rdx, %rsi
	addq	%r8, %rsi
	addq	$16, %rcx
	movq	%rsi, %r8
	cmpq	%rcx, %r11
	jne	.L175
	movq	%r15, 168(%rsp)
	movq	184(%rsp), %r15
	movq	%r14, 160(%rsp)
	movq	%rbx, %r14
	movq	96(%rsp), %rbx
	movq	%rsi, 16(%r15)
	movq	8(%rsp), %rdx
	movq	%r14, %rdi
	movq	%r12, (%r15)
	movq	%rbx, %rsi
	movq	%rax, 8(%r15)
	call	memcpy@PLT
	movq	16(%rsp), %rax
	movl	(%rax,%rbp,4), %eax
	jmp	.L174
	.p2align 4,,10
	.p2align 3
.L154:
	movq	176(%rsp), %rsi
	testl	%ecx, %ecx
	cmovne	152(%rsp), %rsi
.L162:
	movq	8(%rsp), %rdx
	movq	%r14, %rdi
	imulq	%rdx, %r13
	addq	%r13, %rsi
	call	memcpy@PLT
	movq	16(%rsp), %rax
	movl	(%rax,%rbp,4), %eax
	jmp	.L161
	.p2align 4,,10
	.p2align 3
.L186:
	movq	152(%rsp), %rsi
	jmp	.L162
.L183:
	movl	$-1, %eax
	jmp	.L136
.L212:
	call	__stack_chk_fail@PLT
	.cfi_endproc
.LFE23:
	.size	cf_eval, .-cf_eval
	.p2align 4
	.globl	cf_rows
	.type	cf_rows, @function
cf_rows:
.LFB24:
	.cfi_startproc
	endbr64
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	vpxor	%xmm0, %xmm0, %xmm0
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$264, %rsp
	.cfi_def_cfa_offset 320
	cmpl	$4096, %esi
	movq	320(%rsp), %rax
	movq	%rdx, 72(%rsp)
	movl	%edi, 60(%rsp)
	movq	%rax, 64(%rsp)
	movq	328(%rsp), %rax
	movl	%r9d, 100(%rsp)
	movq	%rax, 136(%rsp)
	movq	336(%rsp), %rax
	movq	%rax, 120(%rsp)
	setg	%al
	cmpl	$16, %r9d
	setg	%dl
	orb	%dl, %al
	movq	%fs:40, %rcx
	movq	%rcx, 248(%rsp)
	movq	344(%rsp), %rcx
	movl	%edi, 208(%rsp)
	movl	$0, 236(%rsp)
	movl	%esi, 212(%rsp)
	movl	%r8d, 216(%rsp)
	vmovdqu	%xmm0, 220(%rsp)
	jne	.L266
	cmpl	$512, %edi
	jle	.L297
.L266:
	movl	$-1, %eax
.L214:
	movq	248(%rsp), %rdx
	subq	%fs:40, %rdx
	jne	.L298
	addq	$264, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%rbp
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	ret
.L297:
	.cfi_restore_state
	movslq	%r9d, %rax
	movq	%rcx, %rdi
	movl	%esi, %r13d
	xorl	%esi, %esi
	movq	%rax, %rbx
	movq	%rax, 160(%rsp)
	salq	$5, %rax
	movl	%r8d, %r12d
	leal	1(%rbx), %edx
	movq	%rax, 168(%rsp)
	movslq	%edx, %rdx
	imulq	%rax, %rdx
	call	memset@PLT
	movq	%rax, %rcx
	testl	%ebx, %ebx
	jle	.L264
	movl	60(%rsp), %eax
	movq	%rcx, 152(%rsp)
	movl	$0, 144(%rsp)
	addl	%eax, %eax
	movl	%r13d, 176(%rsp)
	cltq
	movl	%r12d, 180(%rsp)
	movq	%rax, 112(%rsp)
	movl	$0, 148(%rsp)
.L217:
	leaq	yi.4@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movl	60(%rsp), %edx
	movq	%rax, %r10
	leaq	yi.4@dtpoff(%rax), %r11
	leaq	yr.5@dtpoff(%rax), %r9
	xorl	%eax, %eax
	testl	%edx, %edx
	jle	.L294
	movq	%r9, 80(%rsp)
	xorl	%ebx, %ebx
	movq	%r11, 104(%rsp)
	movq	%r10, 128(%rsp)
	.p2align 4
	.p2align 3
.L228:
	movslq	%eax, %r12
	movl	144(%rsp), %edx
	xorl	%ebp, %ebp
	movl	%eax, 96(%rsp)
	imulq	$1668, %r12, %rsi
	movl	$0, 40(%rsp)
	movl	%ebp, %r13d
	addl	%eax, %edx
	imulq	$6672, %r12, %r14
	movslq	%edx, %rdx
	imulq	112(%rsp), %rdx
	movq	%rsi, 24(%rsp)
	imulq	$834, %r12, %rsi
	movl	60(%rsp), %r12d
	movq	%rdx, %r15
	movq	%rdx, 48(%rsp)
	salq	$4, %r15
	movq	%rsi, 32(%rsp)
	addq	64(%rsp), %r15
	jmp	.L220
	.p2align 4,,10
	.p2align 3
.L268:
	movl	%eax, %r13d
.L220:
	movq	(%r15), %r8
	movq	8(%r15), %r9
	movq	%r8, %rax
	orq	%r9, %rax
	je	.L218
	movabsq	$4611686018427387903, %r10
	xorl	%r11d, %r11d
	movabsq	$9223372036854775806, %rax
	addq	%r8, %r10
	adcq	%r9, %r11
	cmpq	%r10, %rax
	movq	%rbx, %rax
	sbbq	%r11, %rax
	jnc	.L219
	movq	$-1, %r10
	movq	$-2, %rax
	movabsq	$70368744177663, %r11
	addq	%r8, %r10
	adcq	%r9, %r11
	cmpq	%r10, %rax
	movabsq	$140737488355327, %rax
	sbbq	%r11, %rax
	jc	.L226
	movl	$1, 40(%rsp)
.L219:
	movq	%r8, (%rsp)
	movq	%r9, 8(%rsp)
	leaq	yi.4@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movslq	%ebp, %rdi
	movq	24(%rsp), %rcx
	addl	$1, %ebp
	leaq	(%r14,%rdi), %r10
	movq	(%rsp), %r8
	movq	8(%rsp), %r9
	movw	%r13w, 4+yr.5@dtpoff(%rax,%r10,2)
	leaq	128(%rdi,%rcx), %r10
	movq	32(%rsp), %rcx
	movq	%r8, 8+yr.5@dtpoff(%rax,%r10,8)
	leaq	320(%rdi,%rcx), %rdi
	salq	$4, %rdi
	movq	%r8, 16+yr.5@dtpoff(%rdi,%rax)
	movq	%r9, 24+yr.5@dtpoff(%rdi,%rax)
.L218:
	leal	1(%r13), %eax
	addq	$16, %r15
	cmpl	%eax, %r12d
	jne	.L268
	movq	48(%rsp), %rdx
	movl	%ebp, %ecx
	movq	80(%rsp), %rsi
	movl	%r13d, %ebp
	movslq	60(%rsp), %r10
	movslq	96(%rsp), %r12
	movl	$0, 48(%rsp)
	movl	%ecx, (%rsi)
	movq	64(%rsp), %rcx
	addq	%r10, %rdx
	movl	40(%rsp), %edi
	movq	%r10, 88(%rsp)
	salq	$4, %rdx
	leaq	(%rcx,%rdx), %r13
	movl	%edi, 13328(%rsi)
	xorl	%edx, %edx
	imulq	$6672, %r12, %rcx
	movq	%rcx, 24(%rsp)
	imulq	$1668, %r12, %rcx
	movq	%rcx, 32(%rsp)
	imulq	$834, %r12, %rcx
	xorl	%r12d, %r12d
	movq	%rcx, 40(%rsp)
	jmp	.L227
	.p2align 4,,10
	.p2align 3
.L269:
	addl	$1, %r12d
.L227:
	movq	0(%r13), %r14
	movq	8(%r13), %r15
	movq	%r14, %rax
	orq	%r15, %rax
	je	.L224
	movabsq	$4611686018427387903, %r10
	xorl	%r11d, %r11d
	movabsq	$9223372036854775806, %rax
	addq	%r14, %r10
	adcq	%r15, %r11
	cmpq	%r10, %rax
	movq	%rbx, %rax
	sbbq	%r11, %rax
	jnc	.L225
	movq	$-1, %r10
	movq	$-2, %rax
	movabsq	$70368744177663, %r11
	addq	%r14, %r10
	adcq	%r15, %r11
	cmpq	%r10, %rax
	movabsq	$140737488355327, %rax
	sbbq	%r11, %rax
	jc	.L226
	movl	$1, 48(%rsp)
.L225:
	movl	%edx, (%rsp)
	leaq	yi.4@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movslq	(%rsp), %rdi
	movq	24(%rsp), %rcx
	leaq	(%rcx,%rdi), %r10
	movq	32(%rsp), %rcx
	movq	%rdi, %rdx
	addl	$1, %edx
	movw	%r12w, 4+yi.4@dtpoff(%rax,%r10,2)
	leaq	128(%rdi,%rcx), %r10
	movq	40(%rsp), %rcx
	movq	%r14, 8+yi.4@dtpoff(%rax,%r10,8)
	leaq	320(%rdi,%rcx), %rdi
	salq	$4, %rdi
	movq	%r14, 16+yi.4@dtpoff(%rdi,%rax)
	movq	%r15, 24+yi.4@dtpoff(%rdi,%rax)
.L224:
	addq	$16, %r13
	cmpl	%r12d, %ebp
	jne	.L269
	movq	104(%rsp), %rcx
	movl	48(%rsp), %edi
	movl	96(%rsp), %eax
	movq	88(%rsp), %r10
	movl	%edx, (%rcx)
	addq	$13344, %rcx
	movl	%edi, -16(%rcx)
	addl	$1, %eax
	addq	$13344, 80(%rsp)
	movq	%rcx, 104(%rsp)
	cmpl	%eax, 100(%rsp)
	jne	.L228
	movq	%r10, %r8
	movq	128(%rsp), %r10
.L223:
	movq	112(%rsp), %rax
	salq	$4, %r8
	movl	$-1, 96(%rsp)
	movq	%r8, 128(%rsp)
	movq	152(%rsp), %rbp
	salq	$4, %rax
	movq	%r10, 192(%rsp)
	movq	%rax, 48(%rsp)
	imulq	$13344, 160(%rsp), %rax
	leaq	yr.5@dtpoff(%rax,%r10), %rax
	movq	%rax, 104(%rsp)
	leaq	208(%rsp), %rax
	movq	%rax, 184(%rsp)
.L263:
	movq	184(%rsp), %rdi
	call	clr
	movq	136(%rsp), %rax
	movq	%rbp, 200(%rsp)
	movq	%rax, 88(%rsp)
	movl	96(%rsp), %eax
	movl	%eax, 40(%rsp)
	movq	192(%rsp), %rax
	leaq	yi.4@dtpoff(%rax), %r15
	leaq	yr.5@dtpoff(%rax), %r14
	movq	%r15, 32(%rsp)
	.p2align 4
	.p2align 3
.L240:
	cmpl	$-1, 96(%rsp)
	je	.L299
	movslq	40(%rsp), %rbx
	imulq	48(%rsp), %rbx
	movq	120(%rsp), %rax
	addq	%rbx, %rax
	movq	%rax, 24(%rsp)
.L230:
	movl	60(%rsp), %eax
	testl	%eax, %eax
	jle	.L231
	xorl	%ebp, %ebp
	xorl	%ebx, %ebx
	movq	%r14, 80(%rsp)
	xorl	%r12d, %r12d
	movl	%ebp, %r15d
	movl	%ebx, %r14d
	movq	24(%rsp), %rbp
	movl	%eax, %r13d
	jmp	.L234
	.p2align 4,,10
	.p2align 3
.L270:
	movl	%eax, %r15d
.L234:
	movq	0(%rbp), %r8
	movq	8(%rbp), %r9
	movq	%r8, %rax
	orq	%r9, %rax
	je	.L232
	movabsq	$4611686018427387903, %rsi
	xorl	%edi, %edi
	movabsq	$9223372036854775806, %rax
	addq	%r8, %rsi
	adcq	%r9, %rdi
	cmpq	%rsi, %rax
	movq	%r12, %rax
	sbbq	%rdi, %rax
	jnc	.L233
	movq	$-1, %rsi
	movq	$-2, %rax
	movabsq	$70368744177663, %rdi
	addq	%r8, %rsi
	adcq	%r9, %rdi
	cmpq	%rsi, %rax
	movabsq	$140737488355327, %rax
	sbbq	%rdi, %rax
	jc	.L226
	movl	$1, %ebx
.L233:
	movq	%r8, (%rsp)
	movq	%r9, 8(%rsp)
	leaq	yi.4@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movq	(%rsp), %r8
	movq	8(%rsp), %r9
	movq	%rax, %rsi
	movslq	%r14d, %rax
	addl	$1, %r14d
	movw	%r15w, 4+br.3@dtpoff(%rsi,%rax,2)
	movq	%r8, 1032+br.3@dtpoff(%rsi,%rax,8)
	salq	$4, %rax
	movq	%r8, 5136+br.3@dtpoff(%rax,%rsi)
	movq	%r9, 5144+br.3@dtpoff(%rax,%rsi)
.L232:
	leal	1(%r15), %eax
	addq	$16, %rbp
	cmpl	%eax, %r13d
	jne	.L270
	leaq	yi.4@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movl	%ebx, %r13d
	movl	%r14d, %ebx
	movq	80(%rsp), %r14
	movq	24(%rsp), %r12
	addq	128(%rsp), %r12
	movl	%r15d, %ebp
	movl	$0, (%rsp)
	movq	%r14, 24(%rsp)
	xorl	%r15d, %r15d
	xorl	%r14d, %r14d
	movl	%ebx, br.3@dtpoff(%rax)
	movq	%r12, %rbx
	movl	%r13d, 13328+br.3@dtpoff(%rax)
	jmp	.L239
	.p2align 4,,10
	.p2align 3
.L271:
	addl	$1, %r14d
.L239:
	movq	(%rbx), %r12
	movq	8(%rbx), %r13
	movq	%r12, %rax
	orq	%r13, %rax
	je	.L237
	movabsq	$4611686018427387903, %rsi
	xorl	%edi, %edi
	movabsq	$9223372036854775806, %rax
	addq	%r12, %rsi
	adcq	%r13, %rdi
	cmpq	%rsi, %rax
	movl	$0, %eax
	sbbq	%rdi, %rax
	jnc	.L238
	movq	$-1, %rsi
	movq	$-2, %rax
	movabsq	$70368744177663, %rdi
	addq	%r12, %rsi
	adcq	%r13, %rdi
	cmpq	%rsi, %rax
	movabsq	$140737488355327, %rax
	sbbq	%rdi, %rax
	jc	.L226
	movl	$1, (%rsp)
.L238:
	leaq	yi.4@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movq	%rax, %rsi
	movslq	%r15d, %rax
	addl	$1, %r15d
	movw	%r14w, 4+bi.2@dtpoff(%rsi,%rax,2)
	movq	%r12, 1032+bi.2@dtpoff(%rsi,%rax,8)
	salq	$4, %rax
	movq	%r12, 5136+bi.2@dtpoff(%rax,%rsi)
	movq	%r13, 5144+bi.2@dtpoff(%rax,%rsi)
.L237:
	addq	$16, %rbx
	cmpl	%ebp, %r14d
	jne	.L271
	movq	24(%rsp), %r14
	movl	%r15d, %r13d
.L236:
	leaq	yi.4@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movl	60(%rsp), %ebp
	movq	%r14, %rcx
	xorl	%r9d, %r9d
	movq	72(%rsp), %rsi
	movl	%ebp, %edi
	movq	%rax, %r12
	movl	%r13d, bi.2@dtpoff(%rax)
	movl	(%rsp), %eax
	leaq	AccR@dtpoff(%r12), %r13
	movl	%eax, 13328+bi.2@dtpoff(%r12)
	leaq	br.3@dtpoff(%r12), %rax
	movq	%r13, %rdx
	movq	%rax, %r8
	movq	%rax, (%rsp)
	call	addp.isra.0
	movq	32(%rsp), %r15
	movq	%r13, %rdx
	movl	%ebp, %edi
	movq	72(%rsp), %rsi
	movl	$1, %r9d
	leaq	bi.2@dtpoff(%r12), %r8
	movq	%r15, %rcx
	call	addp.isra.0
	movq	72(%rsp), %rbx
	movq	%r14, %rcx
	xorl	%r9d, %r9d
	leaq	bi.2@dtpoff(%r12), %r8
	movl	%ebp, %edi
	leaq	AccI@dtpoff(%r12), %rdx
	addq	$13344, %r14
	movq	%rbx, %rsi
	call	addp.isra.0
	movq	(%rsp), %r8
	movq	%r15, %rcx
	movq	%rbx, %rsi
	xorl	%r9d, %r9d
	movl	%ebp, %edi
	leaq	AccI@dtpoff(%r12), %rdx
	addq	$13344, %r15
	call	addp.isra.0
	movq	48(%rsp), %rbx
	movq	%r15, 32(%rsp)
	addq	%rbx, 88(%rsp)
	movl	100(%rsp), %ebx
	addl	%ebx, 40(%rsp)
	cmpq	104(%rsp), %r14
	jne	.L240
	movq	200(%rsp), %rbp
	movl	96(%rsp), %ebx
	cmpl	%ebx, 148(%rsp)
	je	.L300
.L241:
	movl	176(%rsp), %ebx
	addl	$1, 96(%rsp)
	testl	%ebx, %ebx
	jle	.L242
	movq	24(%rbp), %rax
	movq	0(%rbp), %r14
	movq	8(%rbp), %r12
	movq	16(%rbp), %r13
	movq	%rax, (%rsp)
	leaq	yi.4@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	leaq	AccR@dtpoff(%rax), %r15
	leaq	AccI@dtpoff(%rax), %r11
	movl	big_used@dtpoff(%rax), %eax
	testl	%eax, %eax
	jne	.L243
	movslq	%ebx, %rax
	movq	%rbp, 40(%rsp)
	movq	%r12, %r9
	salq	$4, %rax
	addq	%r15, %rax
	movq	%rax, 32(%rsp)
	jmp	.L252
.L301:
	xorl	%ebx, %ebx
	leaq	(%rcx,%r14), %r12
	xorl	%edi, %edi
.L245:
	addq	%r14, %rcx
	adcq	$0, %rbx
	movq	%rbx, %rcx
	xorl	%ebx, %ebx
	addq	%rsi, %rcx
	movq	(%r11), %rsi
	adcq	%rdi, %rbx
	movq	%rcx, %rax
	movq	8(%r11), %rdi
	addq	%r9, %rax
	movq	%rbx, %rdx
	movq	%rsi, %rbp
	adcq	$0, %rdx
	xorl	%ebx, %ebx
	movq	%rdx, %rcx
	addq	%r8, %rcx
	movq	%rdi, %r8
	adcq	$0, %rbx
	addq	%r13, %rcx
	adcq	$0, %rbx
	xorl	%r9d, %r9d
	addq	65536(%r11), %r8
	adcq	65544(%r11), %r9
	movq	%rbx, 24(%rsp)
	movq	%r9, %r10
	testq	%r9, %r9
	js	.L248
	xorl	%edi, %edi
	leaq	(%rsi,%r12), %r14
	xorl	%r9d, %r9d
.L249:
	addq	%r12, %rsi
	adcq	$0, %rdi
	xorl	%edx, %edx
	movq	%rdi, %rsi
	xorl	%edi, %edi
	addq	%r8, %rax
	adcq	%r9, %rdx
	addq	%rsi, %rax
	adcq	%rdi, %rdx
	movq	%rax, %r9
	xorl	%ebx, %ebx
	movq	%rdx, %rax
	xorl	%edx, %edx
	addq	%r10, %rcx
	adcq	$0, %rbx
	addq	%rax, %rcx
	adcq	%rdx, %rbx
	movq	%rcx, %r13
	addq	$16, %r15
	addq	$16, %r11
	movq	%rbx, %rax
	movq	24(%rsp), %rbx
	addq	%rbx, %rax
	addq	%rax, (%rsp)
	cmpq	32(%rsp), %r15
	je	.L296
.L252:
	movq	8(%r15), %rbx
	movq	(%r15), %rcx
	xorl	%edi, %edi
	movq	%rbx, %rsi
	addq	65536(%r15), %rsi
	movq	%rcx, %rax
	adcq	65544(%r15), %rdi
	movq	%rdi, %r8
	testq	%rdi, %rdi
	jns	.L301
	movq	%rdi, %rdx
	notq	%rdx
	testq	%rcx, %rcx
	jne	.L246
	testq	%rsi, %rsi
	jne	.L247
	negq	%r8
	movq	%r14, %r12
	xorl	%esi, %esi
	xorl	%edi, %edi
	xorl	%ecx, %ecx
	xorl	%ebx, %ebx
	jmp	.L245
	.p2align 4,,10
	.p2align 3
.L226:
	movl	$1, %eax
	jmp	.L214
.L303:
	movq	%r12, %r13
.L296:
	movq	40(%rsp), %rbp
	movq	(%rsp), %rax
	movq	%r14, 0(%rbp)
	movq	%r9, 8(%rbp)
	movq	%r13, 16(%rbp)
	movq	%rax, 24(%rbp)
.L242:
	movl	100(%rsp), %ebx
	addq	$32, %rbp
	cmpl	%ebx, 96(%rsp)
	jne	.L263
	movq	152(%rsp), %rdx
	movq	168(%rsp), %rbx
	addl	$1, 148(%rsp)
	movl	148(%rsp), %eax
	leaq	32(%rbx,%rdx), %rbx
	movl	100(%rsp), %edx
	addl	%edx, 144(%rsp)
	movq	%rbx, 152(%rsp)
	cmpl	%eax, %edx
	jne	.L217
.L264:
	xorl	%eax, %eax
	jmp	.L214
	.p2align 4,,10
	.p2align 3
.L299:
	movq	88(%rsp), %rax
	movq	%rax, 24(%rsp)
	jmp	.L230
.L231:
	leaq	yi.4@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	xorl	%r13d, %r13d
	movl	$0, (%rsp)
	movl	$0, br.3@dtpoff(%rax)
	movl	$0, 13328+br.3@dtpoff(%rax)
	jmp	.L236
.L300:
	movl	180(%rsp), %eax
	xorl	%esi, %esi
	xorl	%edi, %edi
	leal	-64(%rax,%rax), %ecx
	testb	$64, %cl
	sete	%sil
	setne	%dil
	shlx	%rcx, %rsi, %rsi
	shlx	%rcx, %rdi, %rdi
	subq	%rsi, 65536(%r13)
	sbbq	%rdi, 65544(%r13)
	jmp	.L241
.L248:
	movq	%r9, %r13
	notq	%r13
	testq	%rsi, %rsi
	jne	.L250
	testq	%r8, %r8
	jne	.L251
	negq	%r10
	movq	%r12, %r14
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	xorl	%esi, %esi
	xorl	%edi, %edi
	jmp	.L249
.L250:
	movq	%r12, %r14
	negq	%rsi
	xorl	%edi, %edi
	notq	%r8
	subq	%rbp, %r14
	xorl	%r9d, %r9d
	movq	%r13, %r10
	jmp	.L249
.L246:
	movq	%r14, %r12
	negq	%rcx
	xorl	%ebx, %ebx
	notq	%rsi
	subq	%rax, %r12
	xorl	%edi, %edi
	movq	%rdx, %r8
	jmp	.L245
.L251:
	negq	%r8
	xorl	%r9d, %r9d
	movq	%r12, %r14
	movq	%r13, %r10
	xorl	%esi, %esi
	xorl	%edi, %edi
	jmp	.L249
.L247:
	negq	%rsi
	xorl	%edi, %edi
	movq	%r14, %r12
	movq	%rdx, %r8
	xorl	%ecx, %ecx
	xorl	%ebx, %ebx
	jmp	.L245
.L243:
	movslq	176(%rsp), %rax
	movq	%rbp, 40(%rsp)
	movq	%r12, %r9
	movq	%r13, %rbp
	salq	$4, %rax
	addq	%r15, %rax
	movq	%rax, 32(%rsp)
	jmp	.L262
.L254:
	xorl	%ebx, %ebx
	leaq	(%rcx,%r14), %r10
	xorl	%edi, %edi
.L256:
	addq	%r14, %rcx
	adcq	$0, %rbx
	movq	%rbx, %rcx
	xorl	%ebx, %ebx
	addq	%rsi, %rcx
	adcq	%rdi, %rbx
	movq	%rcx, %rax
	addq	%r9, %rax
	movq	%rbx, %rdx
	adcq	$0, %rdx
	xorl	%ebx, %ebx
	movq	%rdx, %rcx
	addq	%r8, %rcx
	adcq	$0, %rbx
	addq	%rbp, %rcx
	adcq	$0, %rbx
	movq	%rcx, %r12
	movq	(%r11), %rcx
	xorl	%edi, %edi
	movq	%rbx, 24(%rsp)
	movq	8(%r11), %rbx
	movq	%rcx, %r9
	movq	%rbx, %rsi
	addq	65536(%r11), %rsi
	adcq	65544(%r11), %rdi
	movq	%rdi, %r8
	addq	131072(%r11), %r8
	js	.L302
	xorl	%ebx, %ebx
	leaq	(%rcx,%r10), %r14
	xorl	%edi, %edi
.L260:
	addq	%r10, %rcx
	adcq	$0, %rbx
	xorl	%edx, %edx
	movq	%rbx, %rcx
	xorl	%ebx, %ebx
	addq	%rsi, %rax
	adcq	%rdi, %rdx
	addq	%rcx, %rax
	adcq	%rbx, %rdx
	movq	%rax, %r9
	xorl	%r13d, %r13d
	movq	24(%rsp), %rbx
	movq	%rdx, %rax
	xorl	%edx, %edx
	addq	%r8, %r12
	adcq	$0, %r13
	addq	%rax, %r12
	adcq	%rdx, %r13
	movq	%r12, %rbp
	addq	$16, %r15
	addq	$16, %r11
	leaq	(%rbx,%r13), %rax
	addq	%rax, (%rsp)
	cmpq	%r15, 32(%rsp)
	je	.L303
.L262:
	movq	8(%r15), %rbx
	movq	(%r15), %rcx
	xorl	%edi, %edi
	movq	%rbx, %rsi
	addq	65536(%r15), %rsi
	movq	%rcx, %rax
	adcq	65544(%r15), %rdi
	movq	%rdi, %r8
	addq	131072(%r15), %r8
	jns	.L254
	movq	%r8, %rdx
	notq	%rdx
	testq	%rcx, %rcx
	je	.L255
	movq	%r14, %r10
	negq	%rcx
	xorl	%ebx, %ebx
	notq	%rsi
	subq	%rax, %r10
	xorl	%edi, %edi
	movq	%rdx, %r8
	jmp	.L256
.L302:
	movq	%r8, %rbp
	notq	%rbp
	testq	%rcx, %rcx
	je	.L259
	movq	%r10, %r14
	negq	%rcx
	xorl	%ebx, %ebx
	notq	%rsi
	subq	%r9, %r14
	xorl	%edi, %edi
	movq	%rbp, %r8
	jmp	.L260
.L255:
	testq	%rsi, %rsi
	je	.L257
	negq	%rsi
	xorl	%edi, %edi
	movq	%r14, %r10
	movq	%rdx, %r8
	xorl	%ecx, %ecx
	xorl	%ebx, %ebx
	jmp	.L256
.L259:
	testq	%rsi, %rsi
	je	.L261
	negq	%rsi
	xorl	%edi, %edi
	movq	%r10, %r14
	movq	%rbp, %r8
	xorl	%ecx, %ecx
	xorl	%ebx, %ebx
	jmp	.L260
.L257:
	negq	%r8
	movq	%r14, %r10
	xorl	%esi, %esi
	xorl	%edi, %edi
	xorl	%ecx, %ecx
	xorl	%ebx, %ebx
	jmp	.L256
.L261:
	negq	%r8
	movq	%r10, %r14
	xorl	%esi, %esi
	xorl	%edi, %edi
	xorl	%ecx, %ecx
	xorl	%ebx, %ebx
	jmp	.L260
.L294:
	movl	100(%rsp), %esi
	leaq	yi.4@dtpoff(%r10), %rdx
	leaq	yr.5@dtpoff(%r10), %rax
	xorl	%ecx, %ecx
	.p2align 6
	.p2align 4
	.p2align 3
.L222:
	addl	$1, %ecx
	movl	$0, (%rax)
	addq	$13344, %rdx
	addq	$13344, %rax
	movl	$0, -16(%rax)
	movl	$0, -13344(%rdx)
	movl	$0, -16(%rdx)
	cmpl	%ecx, %esi
	jne	.L222
	movslq	60(%rsp), %r8
	jmp	.L223
.L298:
	call	__stack_chk_fail@PLT
	.cfi_endproc
.LFE24:
	.size	cf_rows, .-cf_rows
	.p2align 4
	.globl	cf_unpack
	.type	cf_unpack, @function
cf_unpack:
.LFB25:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	pushq	%r15
	pushq	%r14
	.cfi_offset 15, -24
	.cfi_offset 14, -32
	movslq	%esi, %r14
	xorl	%esi, %esi
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	.cfi_offset 13, -40
	.cfi_offset 12, -48
	.cfi_offset 3, -56
	movq	%rdi, %rbx
	movq	%r8, %rdi
	andq	$-32, %rsp
	subq	$96, %rsp
	movl	%edx, 12(%rsp)
	movslq	%r9d, %rdx
	salq	$4, %rdx
	movq	%fs:40, %r15
	movq	%r15, 88(%rsp)
	movq	%rcx, %r15
	call	memset@PLT
	testl	%r14d, %r14d
	jle	.L314
	movslq	12(%rsp), %r12
	movq	%rax, 16(%rsp)
	leaq	(%r15,%r14,2), %r14
	movq	%r14, 24(%rsp)
	leal	-1(%r12), %r8d
	movslq	%r8d, %r8
	leaq	32(%rsp,%r8), %r14
.L313:
	vpxor	%xmm0, %xmm0, %xmm0
	movl	$32, %ecx
	movq	%r12, %rdx
	movq	%rbx, %rsi
	vmovdqa	%ymm0, 32(%rsp)
	leaq	32(%rsp), %rdi
	vzeroupper
	call	__memcpy_chk@PLT
	addb	$-128, (%r14)
	js	.L307
.L310:
	movswq	(%r15), %rcx
	movq	32(%rsp), %rax
	movq	48(%rsp), %rsi
	testw	%cx, %cx
	js	.L323
	movq	40(%rsp), %rdx
	movq	%rdx, %rdi
	sarq	$63, %rdi
	cmpq	%rsi, %rdi
	jne	.L319
	cmpq	%rdi, 56(%rsp)
	jne	.L319
	movq	$-1, %rsi
	movq	$-2, %r11
	movabsq	$70368744177663, %rdi
	addq	%rax, %rsi
	adcq	%rdx, %rdi
	cmpq	%rsi, %r11
	movabsq	$140737488355327, %r11
	sbbq	%rdi, %r11
	jc	.L319
	salq	$4, %rcx
	addq	16(%rsp), %rcx
	movq	%rax, (%rcx)
	movq	%rdx, 8(%rcx)
.L312:
	addq	%r12, %rbx
	addq	$2, %r15
	cmpq	24(%rsp), %r15
	jne	.L313
.L314:
	xorl	%eax, %eax
	jmp	.L304
	.p2align 4,,10
	.p2align 3
.L323:
	orq	40(%rsp), %rax
	orq	%rsi, %rax
	orq	56(%rsp), %rax
	je	.L312
	movl	$1, %eax
.L304:
	movq	88(%rsp), %rdx
	subq	%fs:40, %rdx
	jne	.L324
	leaq	-40(%rbp), %rsp
	popq	%rbx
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
.L307:
	.cfi_restore_state
	movl	12(%rsp), %eax
	cmpl	$31, %eax
	jg	.L310
	movl	$32, %edx
	leaq	32(%rsp,%r12), %rdi
	movl	$255, %esi
	subl	%eax, %edx
	call	memset@PLT
	jmp	.L310
	.p2align 4,,10
	.p2align 3
.L319:
	movl	$2, %eax
	jmp	.L304
.L324:
	call	__stack_chk_fail@PLT
	.cfi_endproc
.LFE25:
	.size	cf_unpack, .-cf_unpack
	.p2align 4
	.globl	cf_pack
	.type	cf_pack, @function
cf_pack:
.LFB26:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	andq	$-32, %rsp
	subq	$96, %rsp
	.cfi_offset 15, -24
	.cfi_offset 14, -32
	.cfi_offset 13, -40
	.cfi_offset 12, -48
	.cfi_offset 3, -56
	movq	%rdi, 24(%rsp)
	movq	%fs:40, %rax
	movq	%rax, 88(%rsp)
	xorl	%eax, %eax
	testl	%esi, %esi
	jle	.L325
	movslq	%edx, %rbx
	movslq	%esi, %rsi
	movq	%rcx, %r15
	leaq	31(%rsp,%rbx), %r14
	leaq	(%rcx,%rsi,2), %r12
	jmp	.L330
	.p2align 4,,10
	.p2align 3
.L335:
	salq	$4, %rax
	addq	24(%rsp), %rax
	leaq	32(%rsp), %rsi
	addq	$2, %r15
	movq	(%rax), %rdi
	movq	8(%rax), %rax
	cqto
	movq	%rdi, 32(%rsp)
	movq	%r8, %rdi
	vmovq	%rdx, %xmm0
	movq	%rax, 40(%rsp)
	movq	%rbx, %rdx
	vpunpcklqdq	%xmm0, %xmm0, %xmm0
	vmovdqa	%xmm0, 48(%rsp)
	addb	$-128, (%r14)
	call	memcpy@PLT
	cmpq	%r12, %r15
	je	.L325
.L334:
	leaq	(%rax,%rbx), %r8
.L330:
	movswq	(%r15), %rax
	testw	%ax, %ax
	jns	.L335
	vpxor	%xmm1, %xmm1, %xmm1
	movq	%rbx, %rdx
	leaq	32(%rsp), %rsi
	movq	%r8, %rdi
	movq	$0, 32(%rsp)
	addq	$2, %r15
	movq	$0, 40(%rsp)
	vmovdqa	%xmm1, 48(%rsp)
	addb	$-128, (%r14)
	call	memcpy@PLT
	cmpq	%r15, %r12
	jne	.L334
.L325:
	movq	88(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L336
	leaq	-40(%rbp), %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	.cfi_remember_state
	.cfi_def_cfa 7, 8
	ret
.L336:
	.cfi_restore_state
	call	__stack_chk_fail@PLT
	.cfi_endproc
.LFE26:
	.size	cf_pack, .-cf_pack
	.p2align 4
	.globl	cf_eval2
	.type	cf_eval2, @function
cf_eval2:
.LFB27:
	.cfi_startproc
	endbr64
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$264, %rsp
	.cfi_def_cfa_offset 320
	movq	320(%rsp), %rax
	movl	%edi, 108(%rsp)
	movq	352(%rsp), %r15
	movq	%rax, 32(%rsp)
	movq	328(%rsp), %rax
	movq	%rax, 88(%rsp)
	movq	336(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	344(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	360(%rsp), %rax
	movq	%rax, 128(%rsp)
	movq	368(%rsp), %rax
	movq	%rax, 136(%rsp)
	movq	376(%rsp), %rax
	movq	%rax, 144(%rsp)
	movq	384(%rsp), %rax
	movq	%rax, 152(%rsp)
	movq	392(%rsp), %rax
	movq	400(%rsp), %r13
	movq	408(%rsp), %r12
	movq	%rax, 16(%rsp)
	movq	%fs:40, %r14
	movq	%r14, 248(%rsp)
	movq	416(%rsp), %r14
	movl	%edi, 208(%rsp)
	movl	$0, 220(%rsp)
	movl	%esi, 212(%rsp)
	movl	%r8d, 216(%rsp)
	movq	%rdx, 224(%rsp)
	movq	%rcx, 232(%rsp)
	cmpl	$512, %edi
	jg	.L380
	cmpl	$4096, %esi
	jg	.L380
	sall	$5, %edi
	movl	%r9d, %ebp
	movl	%r8d, 24(%rsp)
	movslq	%edi, %rbx
	movq	%rbx, 8(%rsp)
	leaq	zero.1@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movl	$16384, %ecx
	movq	%rbx, %rdx
	xorl	%esi, %esi
	leaq	zero.1@dtpoff(%rax), %rdi
	call	__memset_chk@PLT
	movslq	%ebp, %rax
	xorl	%esi, %esi
	movq	%r13, %rdi
	movq	%rax, %rbx
	movq	%rax, 80(%rsp)
	salq	$5, %rbx
	movq	%rbx, %rdx
	call	memset@PLT
	xorl	%esi, %esi
	movq	%rbx, %rdx
	movq	%r12, %rdi
	call	memset@PLT
	xorl	%esi, %esi
	movq	%rbx, %rdx
	movq	%r14, %rdi
	call	memset@PLT
	testl	%ebp, %ebp
	jle	.L377
	movl	108(%rsp), %eax
	movzbl	24(%rsp), %ecx
	xorl	%edx, %edx
	xorl	%esi, %esi
	movq	%r15, 72(%rsp)
	addl	%eax, %eax
	movq	%r12, 56(%rsp)
	movl	%eax, 104(%rsp)
	movl	$1, %eax
	shldq	%cl, %rax, %rdx
	testb	$64, %cl
	shlx	%rcx, %rax, %rax
	movq	%r14, 24(%rsp)
	cmovne	%rax, %rdx
	cmovne	%rsi, %rax
	movq	%r13, 64(%rsp)
	xorl	%ebp, %ebp
	leaq	.L344(%rip), %r13
	movq	%rax, 112(%rsp)
	movq	%rdx, 120(%rsp)
.L376:
	movq	40(%rsp), %rax
	movq	8(%rsp), %rdi
	movl	%ebp, 52(%rsp)
	movq	16(%rsp), %rdx
	movslq	(%rax,%rbp,4), %rax
	imulq	%rdi, %rax
	leaq	(%rdx,%rax), %r12
	movq	32(%rsp), %rax
	movl	(%rax,%rbp,4), %r14d
	cmpl	$3, %r14d
	jle	.L381
	movq	88(%rsp), %rax
	movslq	(%rax,%rbp,4), %rbx
	testl	%ebx, %ebx
	js	.L382
	imulq	%rdi, %rbx
	addq	%rdx, %rbx
.L341:
	leal	-4(%r14), %eax
	cmpl	$3, %eax
	ja	.L384
	movq	96(%rsp), %rax
	movslq	(%rax,%rbp,4), %rdx
	testl	%edx, %edx
	js	.L384
	imulq	8(%rsp), %rdx
	addq	16(%rsp), %rdx
	.p2align 4
	.p2align 3
.L340:
	cmpl	$10, %r14d
	ja	.L402
	movslq	0(%r13,%r14,4), %rax
	addq	%r13, %rax
	notrack jmp	*%rax
	.section	.rodata
	.align 4
	.align 4
.L344:
	.long	.L354-.L344
	.long	.L353-.L344
	.long	.L352-.L344
	.long	.L351-.L344
	.long	.L350-.L344
	.long	.L349-.L344
	.long	.L348-.L344
	.long	.L347-.L344
	.long	.L346-.L344
	.long	.L345-.L344
	.long	.L343-.L344
	.text
	.p2align 4,,10
	.p2align 3
.L381:
	leaq	zero.1@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	leaq	zero.1@dtpoff(%rax), %rbx
	movq	%rbx, %rdx
	jmp	.L340
	.p2align 4,,10
	.p2align 3
.L384:
	leaq	zero.1@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	leaq	zero.1@dtpoff(%rax), %rdx
	jmp	.L340
	.p2align 4,,10
	.p2align 3
.L350:
	movl	104(%rsp), %ecx
	xorl	%eax, %eax
	movq	%rcx, %rdi
	salq	$4, %rcx
	testl	%edi, %edi
	jle	.L356
	.p2align 6
	.p2align 4
	.p2align 3
.L361:
	movq	(%rdx,%rax), %rsi
	movq	8(%rdx,%rax), %rdi
	addq	(%rbx,%rax), %rsi
	adcq	8(%rbx,%rax), %rdi
	movq	%rdi, 8(%r12,%rax)
	movq	%rsi, (%r12,%rax)
	addq	$16, %rax
	cmpq	%rcx, %rax
	jne	.L361
	.p2align 4
	.p2align 3
.L378:
	movl	104(%rsp), %edx
	movq	%r12, %rax
	movq	$-1, %rsi
	movabsq	$70368744177663, %rdi
	movq	$-2, %r9
	movabsq	$140737488355327, %r8
	salq	$4, %rdx
	addq	%r12, %rdx
	jmp	.L375
	.p2align 6
	.p2align 4,,10
	.p2align 3
.L374:
	addq	$16, %rax
	cmpq	%rdx, %rax
	je	.L356
.L375:
	movq	%rsi, %rcx
	addq	(%rax), %rcx
	movq	%rdi, %rbx
	movq	%r8, %r11
	adcq	8(%rax), %rbx
	cmpq	%rcx, %r9
	sbbq	%rbx, %r11
	jnc	.L374
.L402:
	movl	52(%rsp), %eax
	addl	$1, %eax
.L337:
	movq	248(%rsp), %rdx
	subq	%fs:40, %rdx
	jne	.L403
	addq	$264, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%rbp
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L382:
	.cfi_restore_state
	leaq	zero.1@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	leaq	zero.1@dtpoff(%rax), %rbx
	jmp	.L341
	.p2align 4,,10
	.p2align 3
.L345:
	movq	96(%rsp), %rax
	movq	152(%rsp), %rcx
	movslq	(%rax,%rbp,4), %rax
	imulq	8(%rsp), %rax
	addq	%rcx, %rax
	movq	%rax, 176(%rsp)
	leaq	zero.1@tlsld(%rip), %rdi
	call	__tls_get_addr@PLT
	movq	56(%rsp), %r9
	movq	%rbx, %rsi
	movq	64(%rsp), %r8
	movq	176(%rsp), %rdx
	leaq	208(%rsp), %rdi
	leaq	tmp.0@dtpoff(%rax), %rcx
	movq	%rax, %r15
	call	cmul
	testl	%eax, %eax
	jne	.L402
	movl	104(%rsp), %edi
	movq	112(%rsp), %rax
	movq	120(%rsp), %rdx
	subq	tmp.0@dtpoff(%r15), %rax
	sbbq	8+tmp.0@dtpoff(%r15), %rdx
	movq	%rax, tmp.0@dtpoff(%r15)
	movq	%rdx, 8+tmp.0@dtpoff(%r15)
	testl	%edi, %edi
	jle	.L356
	movq	24(%rsp), %rbx
	leal	-1(%rdi), %esi
	leaq	tmp.0@dtpoff(%r15), %rcx
	movq	%r13, 184(%rsp)
	salq	$4, %rsi
	movq	(%rbx), %r10
	movq	8(%rbx), %r9
	leaq	16(%rcx,%rsi), %r11
	movq	16(%rbx), %r8
	movq	%r12, %rbx
	jmp	.L371
	.p2align 4,,10
	.p2align 3
.L404:
	movq	(%rcx), %rax
	movq	8(%rcx), %rdx
.L371:
	movq	%rax, %rdi
	movq	%rdx, %rsi
	negq	%rdi
	adcq	$0, %rsi
	negq	%rsi
	cmovs	%rax, %rdi
	movq	%rdx, %rax
	cmovns	%rsi, %rax
	xorl	%r15d, %r15d
	movq	%rdi, %r14
	movq	%rdi, %r12
	addq	%r10, %r14
	movq	%rax, %r13
	adcq	$0, %r15
	xorl	%edx, %edx
	xorl	%edi, %edi
	movq	%r14, %r10
	addq	%r15, %rax
	adcq	%rdi, %rdx
	addq	%r9, %rax
	adcq	$0, %rdx
	movq	%rax, %r9
	movq	%rdx, %rsi
	addq	%r8, %rsi
	addq	$16, %rcx
	movq	%rsi, %r8
	cmpq	%r11, %rcx
	jne	.L404
	movq	%r12, 192(%rsp)
	movq	%rbx, %r12
	movq	24(%rsp), %rbx
	movq	8(%rsp), %rdx
	movq	%r12, %rdi
	movq	%r13, 200(%rsp)
	movq	%rsi, 16(%rbx)
	movq	176(%rsp), %rsi
	movq	%r14, (%rbx)
	movq	184(%rsp), %r13
	movq	%rax, 8(%rbx)
	call	memcpy@PLT
	jmp	.L378
	.p2align 4,,10
	.p2align 3
.L346:
	movq	72(%rsp), %rax
	movl	$65536, %ecx
	movq	(%rax), %rsi
	movq	8(%rax), %rdi
	movq	%rsi, %rax
	movq	%rdi, %rdx
	addq	$32768, %rax
	movq	%rax, %r10
	adcq	$0, %rdx
	xorl	%eax, %eax
	cmpq	%r10, %rcx
	sbbq	%rdx, %rax
	jc	.L402
	movl	104(%rsp), %r9d
	xorl	%ecx, %ecx
	movq	%r9, %rax
	salq	$4, %r9
	movq	%r9, %r10
	testl	%eax, %eax
	jle	.L356
	.p2align 6
	.p2align 4
	.p2align 3
.L368:
	movq	(%rbx,%rcx), %r8
	movq	8(%rbx,%rcx), %rax
	movq	%r8, %rdx
	imulq	%rsi, %rax
	imulq	%rdi, %rdx
	addq	%rdx, %rax
	movq	%r8, %rdx
	mulx	%rsi, %r8, %r9
	addq	%r9, %rax
	movq	%r8, (%r12,%rcx)
	movq	%rax, 8(%r12,%rcx)
	addq	$16, %rcx
	cmpq	%r10, %rcx
	jne	.L368
	jmp	.L378
	.p2align 4,,10
	.p2align 3
.L347:
	movq	56(%rsp), %r9
	movq	64(%rsp), %r8
	movq	%r12, %rcx
	movq	%rbx, %rsi
	leaq	208(%rsp), %rdi
	call	cmul
	testl	%eax, %eax
	jne	.L402
	movl	104(%rsp), %eax
	testl	%eax, %eax
	jg	.L378
	.p2align 4
	.p2align 3
.L356:
	addq	$16, 72(%rsp)
	addq	$1, %rbp
	addq	$32, 24(%rsp)
	addq	$32, 64(%rsp)
	addq	$32, 56(%rsp)
	cmpq	%rbp, 80(%rsp)
	jne	.L376
.L377:
	xorl	%eax, %eax
	jmp	.L337
	.p2align 4,,10
	.p2align 3
.L349:
	movl	104(%rsp), %ecx
	xorl	%eax, %eax
	movq	%rcx, %rdi
	salq	$4, %rcx
	testl	%edi, %edi
	jle	.L356
	.p2align 6
	.p2align 4
	.p2align 3
.L363:
	movq	(%rbx,%rax), %rsi
	movq	8(%rbx,%rax), %rdi
	subq	(%rdx,%rax), %rsi
	sbbq	8(%rdx,%rax), %rdi
	movq	%rdi, 8(%r12,%rax)
	movq	%rsi, (%r12,%rax)
	addq	$16, %rax
	cmpq	%rcx, %rax
	jne	.L363
	jmp	.L378
	.p2align 4,,10
	.p2align 3
.L348:
	movl	104(%rsp), %edx
	xorl	%eax, %eax
	movq	%rbx, %rsi
	movq	%rdx, %rdi
	salq	$4, %rdx
	testl	%edi, %edi
	jle	.L356
	.p2align 5
	.p2align 4
	.p2align 3
.L364:
	movq	(%rsi,%rax), %rcx
	xorl	%ebx, %ebx
	negq	%rcx
	sbbq	8(%rsi,%rax), %rbx
	movq	%rbx, 8(%r12,%rax)
	movq	%rcx, (%r12,%rax)
	addq	$16, %rax
	cmpq	%rdx, %rax
	jne	.L364
	jmp	.L378
	.p2align 4,,10
	.p2align 3
.L351:
	movq	8(%rsp), %rdx
	xorl	%esi, %esi
	movq	%r12, %rdi
	call	memset@PLT
	movq	88(%rsp), %rax
	vmovdqa	112(%rsp), %xmm1
	movslq	(%rax,%rbp,4), %rax
	salq	$4, %rax
	vmovdqa	%xmm1, (%r12,%rax)
	jmp	.L356
	.p2align 4,,10
	.p2align 3
.L352:
	movq	8(%rsp), %rdx
	xorl	%esi, %esi
	movq	%r12, %rdi
	call	memset@PLT
	movq	72(%rsp), %rax
	movq	128(%rsp), %rbx
	vmovdqa	(%rax), %xmm0
	movq	%rbp, %rax
	salq	$4, %rax
	vmovdqa	%xmm0, (%r12)
	vmovdqa	(%rbx,%rax), %xmm0
	movslq	108(%rsp), %rax
	salq	$4, %rax
	vmovdqa	%xmm0, (%r12,%rax)
	jmp	.L356
	.p2align 4,,10
	.p2align 3
.L353:
	movq	88(%rsp), %rax
	movq	8(%rsp), %rdx
	movq	%r12, %rdi
	movq	144(%rsp), %rsi
	movl	(%rax,%rbp,4), %ecx
	movq	96(%rsp), %rax
	movslq	(%rax,%rbp,4), %rax
	testl	%ecx, %ecx
	cmove	136(%rsp), %rsi
	imulq	%rdx, %rax
	addq	%rax, %rsi
	call	memcpy@PLT
	jmp	.L356
	.p2align 4,,10
	.p2align 3
.L354:
	movq	8(%rsp), %rdx
	xorl	%esi, %esi
	movq	%r12, %rdi
	call	memset@PLT
	jmp	.L356
	.p2align 4,,10
	.p2align 3
.L343:
	movl	104(%rsp), %edx
	testl	%edx, %edx
	jle	.L356
	movq	24(%rsp), %rax
	movq	%r12, 176(%rsp)
	movq	%rbx, %rcx
	movq	%r13, 184(%rsp)
	movq	(%rax), %r10
	movq	8(%rax), %r9
	movq	16(%rax), %r8
	movl	%edx, %eax
	salq	$4, %rax
	leaq	(%rax,%rbx), %r11
	.p2align 4
	.p2align 3
.L373:
	movq	(%rcx), %rdx
	movq	8(%rcx), %rsi
	movq	%rdx, %rdi
	movq	%rsi, %rax
	negq	%rdi
	adcq	$0, %rax
	negq	%rax
	cmovns	%rdi, %rdx
	cmovns	%rax, %rsi
	xorl	%r15d, %r15d
	movq	%rdx, %r14
	movq	%rdx, %r12
	movq	%rsi, %r13
	addq	%r10, %r14
	adcq	$0, %r15
	xorl	%edx, %edx
	xorl	%edi, %edi
	movq	%r14, %r10
	movq	%r15, %rax
	addq	%rsi, %rax
	adcq	%rdi, %rdx
	addq	%r9, %rax
	adcq	$0, %rdx
	movq	%rax, %r9
	movq	%rdx, %rsi
	addq	%r8, %rsi
	addq	$16, %rcx
	movq	%rsi, %r8
	cmpq	%rcx, %r11
	jne	.L373
	movq	24(%rsp), %rcx
	movq	%r12, 160(%rsp)
	movq	176(%rsp), %r12
	movq	%r13, 168(%rsp)
	movq	%r14, (%rcx)
	movq	184(%rsp), %r13
	movq	%rax, 8(%rcx)
	movq	%rsi, 16(%rcx)
	cmpq	%rbx, %r12
	je	.L378
	movq	8(%rsp), %rdx
	movq	%rbx, %rsi
	movq	%r12, %rdi
	call	memmove@PLT
	jmp	.L378
.L380:
	movl	$-1, %eax
	jmp	.L337
.L403:
	call	__stack_chk_fail@PLT
	.cfi_endproc
.LFE27:
	.size	cf_eval2, .-cf_eval2
	.section	.tbss,"awT",@nobits
	.align 16
	.type	tmp.0, @object
	.size	tmp.0, 16384
tmp.0:
	.zero	16384
	.align 16
	.type	zero.1, @object
	.size	zero.1, 16384
zero.1:
	.zero	16384
	.align 16
	.type	bi.2, @object
	.size	bi.2, 13344
bi.2:
	.zero	13344
	.align 16
	.type	br.3, @object
	.size	br.3, 13344
br.3:
	.zero	13344
	.align 16
	.type	yi.4, @object
	.size	yi.4, 213504
yi.4:
	.zero	213504
	.align 16
	.type	yr.5, @object
	.size	yr.5, 213504
yr.5:
	.zero	213504
	.align 16
	.type	tmp.6, @object
	.size	tmp.6, 16384
tmp.6:
	.zero	16384
	.align 16
	.type	zero.7, @object
	.size	zero.7, 16384
zero.7:
	.zero	16384
	.align 16
	.type	bi.8, @object
	.size	bi.8, 13344
bi.8:
	.zero	13344
	.align 16
	.type	br.9, @object
	.size	br.9, 13344
br.9:
	.zero	13344
	.align 16
	.type	ai.10, @object
	.size	ai.10, 13344
ai.10:
	.zero	13344
	.align 16
	.type	ar.11, @object
	.size	ar.11, 13344
ar.11:
	.zero	13344
	.align 4
	.type	big_used, @object
	.size	big_used, 4
big_used:
	.zero	4
	.align 16
	.type	AccI, @object
	.size	AccI, 196608
AccI:
	.zero	196608
	.align 16
	.type	AccR, @object
	.size	AccR, 196608
AccR:
	.zero	196608
	.ident	"GCC: (Ubuntu 15.2.0-16ubuntu1) 15.2.0"
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a"
	.align 8
	.long	1f - 0f
	.long	4f - 1f
	.long	5
0:
	.string	"GNU"
1:
	.align 8
	.long	0xc0000002
	.long	3f - 2f
2:
	.long	0x3
3:
	.align 8
4:

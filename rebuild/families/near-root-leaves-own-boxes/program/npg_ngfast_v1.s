	.file	"npg_ngfast_v1.c"
	.text
	.p2align 4
	.type	run, @function
run:
.LFB32:
	.cfi_startproc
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
	.cfi_offset 15, -24
	.cfi_offset 14, -32
	.cfi_offset 13, -40
	.cfi_offset 12, -48
	.cfi_offset 3, -56
	movq	%rdi, -64(%rsp)
	movslq	20(%rdi), %rax
	testl	%eax, %eax
	jle	.L194
	vbroadcastsd	.LC1(%rip), %ymm1
	movl	%edx, %r15d
	movq	32(%rdi), %rdx
	salq	$2, %rax
	movl	%r15d, -4(%rsp)
	movl	%r15d, %r11d
	movq	%rdx, -24(%rsp)
	movq	40(%rdi), %rdx
	shrl	$2, %r11d
	movq	%rax, -56(%rsp)
	leal	-1(%r15), %eax
	movq	%rdx, -32(%rsp)
	movq	48(%rdi), %rdx
	movl	%eax, -8(%rsp)
	xorl	%eax, %eax
	movq	%rdx, -40(%rsp)
	movq	24(%rdi), %rdx
	movq	%rdx, -48(%rsp)
	.p2align 4
	.p2align 3
.L42:
	movq	-24(%rsp), %rcx
	movq	-40(%rsp), %rbx
	movslq	(%rcx,%rax), %rdi
	movslq	(%rbx,%rax), %rbx
	movq	-32(%rsp), %rcx
	movq	%rbx, %r15
	movq	%rbx, -16(%rsp)
	movq	-48(%rsp), %rbx
	movq	%rdi, %r13
	movslq	(%rcx,%rax), %r8
	salq	$9, %r13
	salq	$9, %r15
	movl	(%rbx,%rax), %r10d
	leaq	(%rsi,%r13), %rdx
	leaq	(%rsi,%r15), %r12
	movq	%r8, %r14
	salq	$9, %r14
	leaq	(%rsi,%r14), %rcx
	cmpl	$5, %r10d
	ja	.L3
	leaq	.L5(%rip), %rbx
	movl	%r10d, %r9d
	movslq	(%rbx,%r9,4), %r9
	addq	%rbx, %r9
	notrack jmp	*%r9
	.section	.rodata
	.align 4
	.align 4
.L5:
	.long	.L10-.L5
	.long	.L9-.L5
	.long	.L8-.L5
	.long	.L7-.L5
	.long	.L6-.L5
	.long	.L4-.L5
	.text
	.p2align 4,,10
	.p2align 3
.L6:
	cmpl	$2, -8(%rsp)
	jbe	.L47
	vmovupd	(%rcx), %ymm0
	leaq	256(%rsi,%r14), %r9
	vmovupd	(%r9), %ymm2
	vaddpd	%ymm0, %ymm0, %ymm3
	vmulpd	%ymm2, %ymm3, %ymm3
	vmulpd	%ymm2, %ymm2, %ymm2
	vfmsub132pd	%ymm0, %ymm2, %ymm0
	vmovupd	%ymm0, (%rdx)
	vmovupd	%ymm3, 256(%rsi,%r13)
	cmpl	$1, %r11d
	je	.L33
	vmovupd	32(%rcx), %ymm0
	vmovupd	32(%r9), %ymm2
	vaddpd	%ymm0, %ymm0, %ymm3
	vmulpd	%ymm2, %ymm3, %ymm3
	vmulpd	%ymm2, %ymm2, %ymm2
	vfmsub132pd	%ymm0, %ymm2, %ymm0
	vmovupd	%ymm0, 32(%rdx)
	vmovupd	%ymm3, 288(%rsi,%r13)
	cmpl	$2, %r11d
	je	.L33
	vmovupd	64(%rcx), %ymm0
	vmovupd	64(%r9), %ymm2
	vaddpd	%ymm0, %ymm0, %ymm3
	vmulpd	%ymm2, %ymm3, %ymm3
	vmulpd	%ymm2, %ymm2, %ymm2
	vfmsub132pd	%ymm0, %ymm2, %ymm0
	vmovupd	%ymm0, 64(%rdx)
	vmovupd	%ymm3, 320(%rsi,%r13)
	cmpl	$3, %r11d
	je	.L33
	vmovupd	96(%rcx), %ymm0
	vmovupd	96(%r9), %ymm2
	vaddpd	%ymm0, %ymm0, %ymm3
	vmulpd	%ymm2, %ymm3, %ymm3
	vmulpd	%ymm2, %ymm2, %ymm2
	vfmsub132pd	%ymm0, %ymm2, %ymm0
	vmovupd	%ymm0, 96(%rdx)
	vmovupd	%ymm3, 352(%rsi,%r13)
	cmpl	$4, %r11d
	je	.L33
	vmovupd	128(%rcx), %ymm0
	vmovupd	128(%r9), %ymm2
	vaddpd	%ymm0, %ymm0, %ymm3
	vmulpd	%ymm2, %ymm3, %ymm3
	vmulpd	%ymm2, %ymm2, %ymm2
	vfmsub132pd	%ymm0, %ymm2, %ymm0
	vmovupd	%ymm0, 128(%rdx)
	vmovupd	%ymm3, 384(%rsi,%r13)
	cmpl	$5, %r11d
	je	.L33
	vmovupd	160(%rcx), %ymm0
	vmovupd	160(%r9), %ymm2
	vaddpd	%ymm0, %ymm0, %ymm3
	vmulpd	%ymm2, %ymm3, %ymm3
	vmulpd	%ymm2, %ymm2, %ymm2
	vfmsub132pd	%ymm0, %ymm2, %ymm0
	vmovupd	%ymm0, 160(%rdx)
	vmovupd	%ymm3, 416(%rsi,%r13)
	cmpl	$6, %r11d
	je	.L33
	vmovupd	192(%rcx), %ymm0
	vmovupd	192(%r9), %ymm2
	vaddpd	%ymm0, %ymm0, %ymm3
	vmulpd	%ymm2, %ymm3, %ymm3
	vmulpd	%ymm2, %ymm2, %ymm2
	vfmsub132pd	%ymm0, %ymm2, %ymm0
	vmovupd	%ymm0, 192(%rdx)
	vmovupd	%ymm3, 448(%rsi,%r13)
	cmpl	$8, %r11d
	jne	.L33
	vmovupd	224(%rcx), %ymm0
	addq	$4, %rax
	vmovupd	224(%r9), %ymm2
	vaddpd	%ymm0, %ymm0, %ymm3
	vmulpd	%ymm2, %ymm3, %ymm3
	vmulpd	%ymm2, %ymm2, %ymm2
	vfmsub132pd	%ymm0, %ymm2, %ymm0
	vmovupd	%ymm0, 224(%rdx)
	vmovupd	%ymm3, 480(%rsi,%r13)
	cmpq	-56(%rsp), %rax
	jne	.L42
	.p2align 4
	.p2align 3
.L197:
	vzeroupper
.L194:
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
.L7:
	.cfi_restore_state
	cmpl	$2, -8(%rsp)
	jbe	.L46
	leaq	256(%rsi,%r15), %r10
	vmovupd	(%rcx), %ymm0
	leaq	256(%rsi,%r14), %r9
	vmovupd	(%r12), %ymm4
	vmovupd	(%r10), %ymm5
	vmovupd	(%r9), %ymm2
	vmulpd	%ymm5, %ymm0, %ymm3
	vfmadd231pd	%ymm2, %ymm4, %ymm3
	vmulpd	%ymm5, %ymm2, %ymm2
	vfmsub132pd	%ymm4, %ymm2, %ymm0
	vmovupd	%ymm0, (%rdx)
	vmovupd	%ymm3, 256(%rsi,%r13)
	cmpl	$1, %r11d
	je	.L28
	vmovupd	32(%rcx), %ymm0
	vmovupd	32(%r10), %ymm5
	vmovupd	32(%r12), %ymm4
	vmovupd	32(%r9), %ymm2
	vmulpd	%ymm5, %ymm0, %ymm3
	vfmadd231pd	%ymm2, %ymm4, %ymm3
	vmulpd	%ymm5, %ymm2, %ymm2
	vfmsub132pd	%ymm4, %ymm2, %ymm0
	vmovupd	%ymm0, 32(%rdx)
	vmovupd	%ymm3, 288(%rsi,%r13)
	cmpl	$2, %r11d
	je	.L28
	vmovupd	64(%rcx), %ymm0
	vmovupd	64(%r10), %ymm5
	vmovupd	64(%r12), %ymm4
	vmovupd	64(%r9), %ymm2
	vmulpd	%ymm5, %ymm0, %ymm3
	vfmadd231pd	%ymm2, %ymm4, %ymm3
	vmulpd	%ymm5, %ymm2, %ymm2
	vfmsub132pd	%ymm4, %ymm2, %ymm0
	vmovupd	%ymm0, 64(%rdx)
	vmovupd	%ymm3, 320(%rsi,%r13)
	cmpl	$3, %r11d
	je	.L28
	vmovupd	96(%rcx), %ymm0
	vmovupd	96(%r10), %ymm5
	vmovupd	96(%r12), %ymm4
	vmovupd	96(%r9), %ymm2
	vmulpd	%ymm5, %ymm0, %ymm3
	vfmadd231pd	%ymm2, %ymm4, %ymm3
	vmulpd	%ymm5, %ymm2, %ymm2
	vfmsub132pd	%ymm4, %ymm2, %ymm0
	vmovupd	%ymm0, 96(%rdx)
	vmovupd	%ymm3, 352(%rsi,%r13)
	cmpl	$4, %r11d
	je	.L28
	vmovupd	128(%rcx), %ymm0
	vmovupd	128(%r10), %ymm5
	vmovupd	128(%r12), %ymm4
	vmovupd	128(%r9), %ymm2
	vmulpd	%ymm5, %ymm0, %ymm3
	vfmadd231pd	%ymm2, %ymm4, %ymm3
	vmulpd	%ymm5, %ymm2, %ymm2
	vfmsub132pd	%ymm4, %ymm2, %ymm0
	vmovupd	%ymm0, 128(%rdx)
	vmovupd	%ymm3, 384(%rsi,%r13)
	cmpl	$5, %r11d
	je	.L28
	vmovupd	160(%rcx), %ymm0
	vmovupd	160(%r10), %ymm5
	vmovupd	160(%r12), %ymm4
	vmovupd	160(%r9), %ymm2
	vmulpd	%ymm5, %ymm0, %ymm3
	vfmadd231pd	%ymm2, %ymm4, %ymm3
	vmulpd	%ymm5, %ymm2, %ymm2
	vfmsub132pd	%ymm4, %ymm2, %ymm0
	vmovupd	%ymm0, 160(%rdx)
	vmovupd	%ymm3, 416(%rsi,%r13)
	cmpl	$6, %r11d
	je	.L28
	vmovupd	192(%rcx), %ymm0
	vmovupd	192(%r10), %ymm5
	vmovupd	192(%r12), %ymm4
	vmovupd	192(%r9), %ymm2
	vmulpd	%ymm5, %ymm0, %ymm3
	vfmadd231pd	%ymm2, %ymm4, %ymm3
	vmulpd	%ymm5, %ymm2, %ymm2
	vfmsub132pd	%ymm4, %ymm2, %ymm0
	vmovupd	%ymm0, 192(%rdx)
	vmovupd	%ymm3, 448(%rsi,%r13)
	cmpl	$8, %r11d
	jne	.L28
	vmovupd	224(%rcx), %ymm0
	vmovupd	224(%r10), %ymm5
	vmovupd	224(%r12), %ymm4
	vmovupd	224(%r9), %ymm2
	vmulpd	%ymm5, %ymm0, %ymm3
	vfmadd231pd	%ymm2, %ymm4, %ymm3
	vmulpd	%ymm5, %ymm2, %ymm2
	vfmsub132pd	%ymm4, %ymm2, %ymm0
	vmovupd	%ymm0, 224(%rdx)
	vmovupd	%ymm3, 480(%rsi,%r13)
	jmp	.L3
	.p2align 4,,10
	.p2align 3
.L8:
	cmpl	$2, -8(%rsp)
	jbe	.L45
	leaq	256(%rsi,%r14), %r9
	vxorpd	(%rcx), %ymm1, %ymm2
	vxorpd	(%r9), %ymm1, %ymm0
	vmovupd	%ymm2, (%rdx)
	vmovupd	%ymm0, 256(%rsi,%r13)
	cmpl	$1, %r11d
	je	.L23
	vxorpd	32(%r9), %ymm1, %ymm0
	vxorpd	32(%rcx), %ymm1, %ymm2
	vmovupd	%ymm2, 32(%rdx)
	vmovupd	%ymm0, 288(%rsi,%r13)
	cmpl	$2, %r11d
	je	.L23
	vxorpd	64(%r9), %ymm1, %ymm0
	vxorpd	64(%rcx), %ymm1, %ymm2
	vmovupd	%ymm2, 64(%rdx)
	vmovupd	%ymm0, 320(%rsi,%r13)
	cmpl	$3, %r11d
	je	.L23
	vxorpd	96(%r9), %ymm1, %ymm0
	vxorpd	96(%rcx), %ymm1, %ymm2
	vmovupd	%ymm2, 96(%rdx)
	vmovupd	%ymm0, 352(%rsi,%r13)
	cmpl	$4, %r11d
	je	.L23
	vxorpd	128(%r9), %ymm1, %ymm0
	vxorpd	128(%rcx), %ymm1, %ymm2
	vmovupd	%ymm2, 128(%rdx)
	vmovupd	%ymm0, 384(%rsi,%r13)
	cmpl	$5, %r11d
	je	.L23
	vxorpd	160(%r9), %ymm1, %ymm0
	vxorpd	160(%rcx), %ymm1, %ymm2
	vmovupd	%ymm2, 160(%rdx)
	vmovupd	%ymm0, 416(%rsi,%r13)
	cmpl	$6, %r11d
	je	.L23
	vxorpd	192(%r9), %ymm1, %ymm0
	vxorpd	192(%rcx), %ymm1, %ymm2
	vmovupd	%ymm2, 192(%rdx)
	vmovupd	%ymm0, 448(%rsi,%r13)
	cmpl	$8, %r11d
	jne	.L23
	vxorpd	224(%r9), %ymm1, %ymm0
	vxorpd	224(%rcx), %ymm1, %ymm2
	vmovupd	%ymm2, 224(%rdx)
	vmovupd	%ymm0, 480(%rsi,%r13)
	jmp	.L3
	.p2align 4,,10
	.p2align 3
.L9:
	cmpl	$2, -8(%rsp)
	jbe	.L44
	leaq	256(%rsi,%r14), %r9
	leaq	256(%rsi,%r15), %r10
	vmovupd	(%rcx), %ymm2
	vmovupd	(%r9), %ymm0
	vsubpd	(%r12), %ymm2, %ymm2
	vsubpd	(%r10), %ymm0, %ymm0
	vmovupd	%ymm2, (%rdx)
	vmovupd	%ymm0, 256(%rsi,%r13)
	cmpl	$1, %r11d
	je	.L17
	vmovupd	32(%r9), %ymm0
	vmovupd	32(%rcx), %ymm2
	vsubpd	32(%r10), %ymm0, %ymm0
	vsubpd	32(%r12), %ymm2, %ymm2
	vmovupd	%ymm2, 32(%rdx)
	vmovupd	%ymm0, 288(%rsi,%r13)
	cmpl	$2, %r11d
	je	.L17
	vmovupd	64(%r9), %ymm0
	vmovupd	64(%rcx), %ymm2
	vsubpd	64(%r10), %ymm0, %ymm0
	vsubpd	64(%r12), %ymm2, %ymm2
	vmovupd	%ymm2, 64(%rdx)
	vmovupd	%ymm0, 320(%rsi,%r13)
	cmpl	$3, %r11d
	je	.L17
	vmovupd	96(%r9), %ymm0
	vmovupd	96(%rcx), %ymm2
	vsubpd	96(%r10), %ymm0, %ymm0
	vsubpd	96(%r12), %ymm2, %ymm2
	vmovupd	%ymm2, 96(%rdx)
	vmovupd	%ymm0, 352(%rsi,%r13)
	cmpl	$4, %r11d
	je	.L17
	vmovupd	128(%r9), %ymm0
	vmovupd	128(%rcx), %ymm2
	vsubpd	128(%r10), %ymm0, %ymm0
	vsubpd	128(%r12), %ymm2, %ymm2
	vmovupd	%ymm2, 128(%rdx)
	vmovupd	%ymm0, 384(%rsi,%r13)
	cmpl	$5, %r11d
	je	.L17
	vmovupd	160(%r9), %ymm0
	vmovupd	160(%rcx), %ymm2
	vsubpd	160(%r10), %ymm0, %ymm0
	vsubpd	160(%r12), %ymm2, %ymm2
	vmovupd	%ymm2, 160(%rdx)
	vmovupd	%ymm0, 416(%rsi,%r13)
	cmpl	$6, %r11d
	je	.L17
	vmovupd	192(%r9), %ymm0
	vmovupd	192(%rcx), %ymm2
	vsubpd	192(%r10), %ymm0, %ymm0
	vsubpd	192(%r12), %ymm2, %ymm2
	vmovupd	%ymm2, 192(%rdx)
	vmovupd	%ymm0, 448(%rsi,%r13)
	cmpl	$8, %r11d
	jne	.L17
	vmovupd	224(%r9), %ymm0
	vmovupd	224(%rcx), %ymm2
	vsubpd	224(%r10), %ymm0, %ymm0
	vsubpd	224(%r12), %ymm2, %ymm2
	vmovupd	%ymm2, 224(%rdx)
	vmovupd	%ymm0, 480(%rsi,%r13)
	jmp	.L3
	.p2align 4,,10
	.p2align 3
.L10:
	cmpl	$2, -8(%rsp)
	jbe	.L43
	leaq	256(%rsi,%r14), %r9
	leaq	256(%rsi,%r15), %r10
	vmovupd	(%r12), %ymm2
	vmovupd	(%r10), %ymm0
	vaddpd	(%rcx), %ymm2, %ymm2
	vaddpd	(%r9), %ymm0, %ymm0
	vmovupd	%ymm2, (%rdx)
	vmovupd	%ymm0, 256(%rsi,%r13)
	cmpl	$1, %r11d
	je	.L12
	vmovupd	32(%r10), %ymm0
	vmovupd	32(%r12), %ymm2
	vaddpd	32(%r9), %ymm0, %ymm0
	vaddpd	32(%rcx), %ymm2, %ymm2
	vmovupd	%ymm2, 32(%rdx)
	vmovupd	%ymm0, 288(%rsi,%r13)
	cmpl	$2, %r11d
	je	.L12
	vmovupd	64(%r10), %ymm0
	vmovupd	64(%r12), %ymm2
	vaddpd	64(%r9), %ymm0, %ymm0
	vaddpd	64(%rcx), %ymm2, %ymm2
	vmovupd	%ymm2, 64(%rdx)
	vmovupd	%ymm0, 320(%rsi,%r13)
	cmpl	$3, %r11d
	je	.L12
	vmovupd	96(%r10), %ymm0
	vmovupd	96(%r12), %ymm2
	vaddpd	96(%r9), %ymm0, %ymm0
	vaddpd	96(%rcx), %ymm2, %ymm2
	vmovupd	%ymm2, 96(%rdx)
	vmovupd	%ymm0, 352(%rsi,%r13)
	cmpl	$4, %r11d
	je	.L12
	vmovupd	128(%r9), %ymm0
	vmovupd	128(%r12), %ymm2
	vaddpd	128(%r10), %ymm0, %ymm0
	vaddpd	128(%rcx), %ymm2, %ymm2
	vmovupd	%ymm2, 128(%rdx)
	vmovupd	%ymm0, 384(%rsi,%r13)
	cmpl	$5, %r11d
	je	.L12
	vmovupd	160(%r10), %ymm0
	vmovupd	160(%r12), %ymm2
	vaddpd	160(%r9), %ymm0, %ymm0
	vaddpd	160(%rcx), %ymm2, %ymm2
	vmovupd	%ymm2, 160(%rdx)
	vmovupd	%ymm0, 416(%rsi,%r13)
	cmpl	$6, %r11d
	je	.L12
	vmovupd	192(%r10), %ymm0
	vmovupd	192(%r12), %ymm2
	vaddpd	192(%r9), %ymm0, %ymm0
	vaddpd	192(%rcx), %ymm2, %ymm2
	vmovupd	%ymm2, 192(%rdx)
	vmovupd	%ymm0, 448(%rsi,%r13)
	cmpl	$8, %r11d
	jne	.L12
	vmovupd	224(%r9), %ymm0
	vmovupd	224(%rcx), %ymm2
	vaddpd	224(%r10), %ymm0, %ymm0
	vaddpd	224(%r12), %ymm2, %ymm2
	vmovupd	%ymm2, 224(%rdx)
	vmovupd	%ymm0, 480(%rsi,%r13)
	jmp	.L3
	.p2align 4,,10
	.p2align 3
.L4:
	movq	-64(%rsp), %rbx
	movq	56(%rbx), %r9
	vmovsd	(%r9,%rax,2), %xmm2
	cmpl	$2, -8(%rsp)
	jbe	.L48
	leaq	256(%rsi,%r14), %r9
	vbroadcastsd	%xmm2, %ymm0
	vmulpd	(%r9), %ymm0, %ymm3
	vmulpd	(%rcx), %ymm0, %ymm4
	vmovupd	%ymm4, (%rdx)
	vmovupd	%ymm3, 256(%rsi,%r13)
	cmpl	$1, %r11d
	je	.L38
	vmulpd	32(%r9), %ymm0, %ymm3
	vmulpd	32(%rcx), %ymm0, %ymm4
	vmovupd	%ymm4, 32(%rdx)
	vmovupd	%ymm3, 288(%rsi,%r13)
	cmpl	$2, %r11d
	je	.L38
	vmulpd	64(%r9), %ymm0, %ymm3
	vmulpd	64(%rcx), %ymm0, %ymm4
	vmovupd	%ymm4, 64(%rdx)
	vmovupd	%ymm3, 320(%rsi,%r13)
	cmpl	$3, %r11d
	je	.L38
	vmulpd	96(%r9), %ymm0, %ymm3
	vmulpd	96(%rcx), %ymm0, %ymm4
	vmovupd	%ymm4, 96(%rdx)
	vmovupd	%ymm3, 352(%rsi,%r13)
	cmpl	$4, %r11d
	je	.L38
	vmulpd	128(%r9), %ymm0, %ymm3
	vmulpd	128(%rcx), %ymm0, %ymm4
	vmovupd	%ymm4, 128(%rdx)
	vmovupd	%ymm3, 384(%rsi,%r13)
	cmpl	$5, %r11d
	je	.L38
	vmulpd	160(%r9), %ymm0, %ymm3
	vmulpd	160(%rcx), %ymm0, %ymm4
	vmovupd	%ymm4, 160(%rdx)
	vmovupd	%ymm3, 416(%rsi,%r13)
	cmpl	$6, %r11d
	je	.L38
	vmulpd	192(%r9), %ymm0, %ymm3
	vmulpd	192(%rcx), %ymm0, %ymm4
	vmovupd	%ymm4, 192(%rdx)
	vmovupd	%ymm3, 448(%rsi,%r13)
	cmpl	$8, %r11d
	jne	.L38
	vmulpd	224(%r9), %ymm0, %ymm2
	vmulpd	224(%rcx), %ymm0, %ymm0
	vmovupd	%ymm0, 224(%rdx)
	vmovupd	%ymm2, 480(%rsi,%r13)
	jmp	.L3
	.p2align 4,,10
	.p2align 3
.L38:
	movl	-4(%rsp), %ebx
	movl	%ebx, %r9d
	andl	$-4, %r9d
	movl	%r9d, %r10d
	cmpl	%r9d, %ebx
	je	.L3
.L37:
	movl	-4(%rsp), %ebx
	subl	%r10d, %ebx
	cmpl	$1, %ebx
	je	.L40
	salq	$6, %r8
	vmovddup	%xmm2, %xmm0
	salq	$6, %rdi
	addq	%r10, %r8
	addq	%r10, %rdi
	vmulpd	256(%rsi,%r8,8), %xmm0, %xmm3
	vmulpd	(%rsi,%r8,8), %xmm0, %xmm0
	vmovupd	%xmm3, 256(%rsi,%rdi,8)
	vmovupd	%xmm0, (%rsi,%rdi,8)
	testb	$1, %bl
	je	.L3
	andl	$-2, %ebx
	addl	%ebx, %r9d
.L40:
	movslq	%r9d, %r9
	vmulsd	256(%rcx,%r9,8), %xmm2, %xmm0
	vmulsd	(%rcx,%r9,8), %xmm2, %xmm2
	vmovsd	%xmm0, 256(%rdx,%r9,8)
	vmovsd	%xmm2, (%rdx,%r9,8)
	.p2align 4
	.p2align 3
.L3:
	addq	$4, %rax
	cmpq	-56(%rsp), %rax
	jne	.L42
	jmp	.L197
	.p2align 4,,10
	.p2align 3
.L17:
	movl	-4(%rsp), %ebx
	movl	%ebx, %r9d
	andl	$-4, %r9d
	movl	%r9d, %r10d
	cmpl	%ebx, %r9d
	je	.L3
.L16:
	movl	-4(%rsp), %r13d
	subl	%r10d, %r13d
	cmpl	$1, %r13d
	je	.L20
	movq	-16(%rsp), %rbx
	salq	$6, %r8
	salq	$6, %rdi
	addq	%r10, %r8
	addq	%r10, %rdi
	salq	$6, %rbx
	vmovupd	(%rsi,%r8,8), %xmm2
	vmovupd	256(%rsi,%r8,8), %xmm0
	addq	%r10, %rbx
	vsubpd	256(%rsi,%rbx,8), %xmm0, %xmm0
	vsubpd	(%rsi,%rbx,8), %xmm2, %xmm2
	vmovupd	%xmm0, 256(%rsi,%rdi,8)
	vmovupd	%xmm2, (%rsi,%rdi,8)
	testb	$1, %r13b
	je	.L3
	andl	$-2, %r13d
	addl	%r13d, %r9d
.L20:
	movslq	%r9d, %r9
	leaq	32(%r9), %rdi
	vmovsd	(%rcx,%r9,8), %xmm2
	vsubsd	(%r12,%r9,8), %xmm2, %xmm2
	vmovsd	(%rcx,%rdi,8), %xmm0
	vsubsd	(%r12,%rdi,8), %xmm0, %xmm0
	vmovsd	%xmm2, (%rdx,%r9,8)
	vmovsd	%xmm0, (%rdx,%rdi,8)
	jmp	.L3
	.p2align 4,,10
	.p2align 3
.L12:
	movl	-4(%rsp), %ebx
	movl	%ebx, %r10d
	andl	$-4, %r10d
	movl	%r10d, %r9d
	cmpl	%ebx, %r10d
	je	.L3
.L11:
	movl	-4(%rsp), %r13d
	subl	%r9d, %r13d
	cmpl	$1, %r13d
	je	.L14
	movq	-16(%rsp), %rbx
	salq	$6, %r8
	salq	$6, %rdi
	addq	%r9, %r8
	addq	%r9, %rdi
	salq	$6, %rbx
	addq	%r9, %rbx
	vmovupd	256(%rsi,%rbx,8), %xmm0
	vmovupd	(%rsi,%rbx,8), %xmm2
	vaddpd	256(%rsi,%r8,8), %xmm0, %xmm0
	vaddpd	(%rsi,%r8,8), %xmm2, %xmm2
	vmovupd	%xmm0, 256(%rsi,%rdi,8)
	vmovupd	%xmm2, (%rsi,%rdi,8)
	testb	$1, %r13b
	je	.L3
	andl	$-2, %r13d
	addl	%r13d, %r10d
.L14:
	movslq	%r10d, %r10
	leaq	32(%r10), %rdi
	vmovsd	(%r12,%r10,8), %xmm2
	vaddsd	(%rcx,%r10,8), %xmm2, %xmm2
	vmovsd	(%r12,%rdi,8), %xmm0
	vaddsd	(%rcx,%rdi,8), %xmm0, %xmm0
	vmovsd	%xmm2, (%rdx,%r10,8)
	vmovsd	%xmm0, (%rdx,%rdi,8)
	jmp	.L3
	.p2align 4,,10
	.p2align 3
.L28:
	movl	-4(%rsp), %ebx
	movl	%ebx, %r9d
	andl	$-4, %r9d
	movl	%r9d, %r10d
	cmpl	%ebx, %r9d
	je	.L3
.L27:
	movl	-4(%rsp), %r13d
	subl	%r10d, %r13d
	cmpl	$1, %r13d
	je	.L30
	movq	-16(%rsp), %rbx
	salq	$6, %r8
	salq	$6, %rdi
	addq	%r10, %r8
	addq	%r10, %rdi
	salq	$6, %rbx
	vmovupd	(%rsi,%r8,8), %xmm0
	vmovupd	256(%rsi,%r8,8), %xmm2
	addq	%r10, %rbx
	vmovupd	256(%rsi,%rbx,8), %xmm5
	vmovupd	(%rsi,%rbx,8), %xmm4
	vmulpd	%xmm5, %xmm0, %xmm3
	vfmadd231pd	%xmm2, %xmm4, %xmm3
	vmulpd	%xmm5, %xmm2, %xmm2
	vmovupd	%xmm3, 256(%rsi,%rdi,8)
	vfmsub132pd	%xmm4, %xmm2, %xmm0
	vmovupd	%xmm0, (%rsi,%rdi,8)
	testb	$1, %r13b
	je	.L3
	andl	$-2, %r13d
	addl	%r13d, %r9d
.L30:
	movslq	%r9d, %r9
	leaq	32(%r9), %rdi
	vmovsd	(%rcx,%r9,8), %xmm0
	vmovsd	(%r12,%r9,8), %xmm2
	vmovsd	(%rcx,%rdi,8), %xmm5
	vmovsd	(%r12,%rdi,8), %xmm4
	vmulsd	%xmm4, %xmm5, %xmm3
	vfmsub231sd	%xmm2, %xmm0, %xmm3
	vmulsd	%xmm5, %xmm2, %xmm2
	vmovsd	%xmm3, (%rdx,%r9,8)
	vfmadd132sd	%xmm4, %xmm2, %xmm0
	vmovsd	%xmm0, (%rdx,%rdi,8)
	jmp	.L3
	.p2align 4,,10
	.p2align 3
.L33:
	movl	-4(%rsp), %ebx
	movl	%ebx, %r9d
	andl	$-4, %r9d
	movl	%r9d, %r10d
	cmpl	%ebx, %r9d
	je	.L3
.L32:
	movl	-4(%rsp), %ebx
	subl	%r10d, %ebx
	cmpl	$1, %ebx
	je	.L35
	salq	$6, %r8
	salq	$6, %rdi
	addq	%r10, %r8
	addq	%r10, %rdi
	vmovupd	256(%rsi,%r8,8), %xmm2
	vmovupd	(%rsi,%r8,8), %xmm0
	vaddpd	%xmm0, %xmm0, %xmm3
	vmulpd	%xmm2, %xmm3, %xmm3
	vmulpd	%xmm2, %xmm2, %xmm2
	vmovupd	%xmm3, 256(%rsi,%rdi,8)
	vfmsub132pd	%xmm0, %xmm2, %xmm0
	vmovupd	%xmm0, (%rsi,%rdi,8)
	testb	$1, %bl
	je	.L3
	andl	$-2, %ebx
	addl	%ebx, %r9d
.L35:
	movslq	%r9d, %r9
	leaq	32(%r9), %rdi
	vmovsd	(%rcx,%r9,8), %xmm0
	vmovsd	(%rcx,%rdi,8), %xmm2
	vmulsd	%xmm2, %xmm2, %xmm3
	vfmsub231sd	%xmm0, %xmm0, %xmm3
	vaddsd	%xmm0, %xmm0, %xmm0
	vmulsd	%xmm2, %xmm0, %xmm0
	vmovsd	%xmm3, (%rdx,%r9,8)
	vmovsd	%xmm0, (%rdx,%rdi,8)
	jmp	.L3
	.p2align 4,,10
	.p2align 3
.L23:
	movl	-4(%rsp), %ebx
	movl	%ebx, %r9d
	andl	$-4, %r9d
	movl	%r9d, %r10d
	cmpl	%ebx, %r9d
	je	.L3
.L22:
	movl	-4(%rsp), %ebx
	subl	%r10d, %ebx
	cmpl	$1, %ebx
	je	.L25
	salq	$6, %r8
	vmovddup	.LC1(%rip), %xmm0
	salq	$6, %rdi
	addq	%r10, %r8
	addq	%r10, %rdi
	vxorpd	256(%rsi,%r8,8), %xmm0, %xmm2
	vxorpd	(%rsi,%r8,8), %xmm0, %xmm0
	vmovupd	%xmm2, 256(%rsi,%rdi,8)
	vmovupd	%xmm0, (%rsi,%rdi,8)
	testb	$1, %bl
	je	.L3
	andl	$-2, %ebx
	addl	%ebx, %r9d
.L25:
	movslq	%r9d, %r9
	leaq	32(%r9), %rdi
	vmovsd	(%rcx,%r9,8), %xmm2
	vxorpd	.LC3(%rip), %xmm2, %xmm2
	vmovsd	(%rcx,%rdi,8), %xmm0
	vxorpd	.LC3(%rip), %xmm0, %xmm0
	vmovsd	%xmm2, (%rdx,%r9,8)
	vmovsd	%xmm0, (%rdx,%rdi,8)
	jmp	.L3
	.p2align 4,,10
	.p2align 3
.L46:
	xorl	%r10d, %r10d
	xorl	%r9d, %r9d
	jmp	.L27
	.p2align 4,,10
	.p2align 3
.L43:
	xorl	%r9d, %r9d
	jmp	.L11
	.p2align 4,,10
	.p2align 3
.L48:
	xorl	%r10d, %r10d
	xorl	%r9d, %r9d
	jmp	.L37
	.p2align 4,,10
	.p2align 3
.L45:
	xorl	%r10d, %r10d
	xorl	%r9d, %r9d
	jmp	.L22
	.p2align 4,,10
	.p2align 3
.L44:
	xorl	%r10d, %r10d
	xorl	%r9d, %r9d
	jmp	.L16
	.p2align 4,,10
	.p2align 3
.L47:
	xorl	%r10d, %r10d
	xorl	%r9d, %r9d
	jmp	.L32
	.cfi_endproc
.LFE32:
	.size	run, .-run
	.p2align 4
	.type	csolve, @function
csolve:
.LFB33:
	.cfi_startproc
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
	subq	$168, %rsp
	.cfi_offset 15, -24
	.cfi_offset 14, -32
	.cfi_offset 13, -40
	.cfi_offset 12, -48
	.cfi_offset 3, -56
	movl	%edi, 48(%rsp)
	movq	%rsi, 160(%rsp)
	movq	%rdx, 120(%rsp)
	movq	%rcx, -40(%rsp)
	movq	%r8, -48(%rsp)
	testl	%edi, %edi
	jle	.L199
	movl	%edi, %eax
	movslq	%edi, %rdi
	movq	%rsi, %rbx
	movq	%rdx, %r14
	leaq	1(%rdi), %rsi
	leaq	8(%rdx), %r11
	movl	%eax, 116(%rsp)
	vxorpd	%xmm4, %xmm4, %xmm4
	leaq	32(%rdx), %rdx
	movq	%rsi, -56(%rsp)
	salq	$3, %rsi
	leaq	0(,%rdi,8), %r12
	movq	%rdx, -32(%rsp)
	leaq	32(%rbx), %rdx
	vmovsd	.LC4(%rip), %xmm5
	movq	%r14, %r10
	movq	%rsi, -64(%rsp)
	leal	-1(%rax), %esi
	leaq	32(%r12), %rax
	movq	%rdx, -8(%rsp)
	leaq	(%r14,%r12), %rdx
	movq	%rdx, -72(%rsp)
	leaq	(%rbx,%r12), %rdx
	movq	%rax, -88(%rsp)
	leaq	16(%rbx), %rax
	movq	%rdi, 144(%rsp)
	movq	%rdx, -80(%rsp)
	movl	%esi, 112(%rsp)
	movq	%rdi, (%rsp)
	movq	$8, 136(%rsp)
	movq	$0, 88(%rsp)
	movq	$0, 40(%rsp)
	movq	$0, -24(%rsp)
	movq	%rax, -96(%rsp)
	movq	%r8, 16(%rsp)
	movl	%esi, 8(%rsp)
	movq	%rbx, 56(%rsp)
	movq	%rcx, %rbx
	.p2align 4
	.p2align 3
.L200:
	movl	48(%rsp), %edi
	movq	56(%rsp), %rsi
	xorl	%ecx, %ecx
	vmovapd	%xmm5, %xmm2
	movl	%edi, %r9d
	subl	116(%rsp), %r9d
	movslq	%r9d, %rax
	movslq	%r9d, %rdx
	jmp	.L203
	.p2align 6
	.p2align 4,,10
	.p2align 3
.L235:
	movslq	%r15d, %rax
.L203:
	vmovsd	(%r10,%rcx), %xmm0
	vmovsd	(%rsi,%rcx), %xmm1
	leal	1(%rax), %r15d
	vandpd	.LC5(%rip), %xmm0, %xmm0
	vandpd	.LC5(%rip), %xmm1, %xmm1
	vaddsd	%xmm1, %xmm0, %xmm0
	vcomisd	%xmm2, %xmm0
	vmaxsd	%xmm2, %xmm0, %xmm2
	cmova	%rax, %rdx
	addq	%r12, %rcx
	cmpl	%r15d, %edi
	jne	.L235
	vcomisd	%xmm4, %xmm2
	jbe	.L296
	movl	40(%rsp), %edi
	movl	%edi, 28(%rsp)
	cmpl	%edx, %r9d
	jne	.L300
	movl	116(%rsp), %r14d
	cmpl	$1, %r14d
	je	.L214
.L304:
	movl	112(%rsp), %r9d
	movl	48(%rsp), %eax
	leal	-2(%r14), %esi
	movq	%r11, 152(%rsp)
	movq	136(%rsp), %r8
	vmovsd	(%r10), %xmm7
	movl	%esi, 64(%rsp)
	leaq	8(,%rsi,8), %r15
	subl	%r9d, %eax
	movq	40(%rsp), %rdi
	movq	56(%rsp), %r13
	movq	%rsi, -16(%rsp)
	movl	%eax, 52(%rsp)
	movq	-72(%rsp), %rax
	vmulsd	%xmm7, %xmm7, %xmm0
	xorl	%esi, %esi
	movq	(%rsp), %rcx
	vmovsd	0(%r13), %xmm8
	movl	%edi, 24(%rsp)
	addq	%r8, %rax
	vxorpd	.LC3(%rip), %xmm7, %xmm7
	movq	%r10, 96(%rsp)
	movq	%rax, 128(%rsp)
	movq	-80(%rsp), %rax
	subq	%rdi, %rcx
	leaq	(%r8,%rax), %rdx
	movq	-88(%rsp), %rax
	vfmadd231sd	%xmm8, %xmm8, %xmm0
	leaq	(%rax,%r8), %rdi
	leal	-1(%r14), %eax
	movl	%eax, 12(%rsp)
	movq	$-16, %rax
	subq	%r13, %rax
	movq	%rax, 80(%rsp)
	vdivsd	%xmm0, %xmm8, %xmm8
	movq	$-40, %rax
	subq	%r8, %rax
	movl	%r9d, %r8d
	andl	$-4, %r9d
	shrl	$2, %r8d
	subl	%r9d, %r14d
	movq	%rax, 72(%rsp)
	movq	128(%rsp), %rax
	salq	$5, %r8
	movl	%r14d, 32(%rsp)
	movq	16(%rsp), %r14
	movl	%r9d, 36(%rsp)
	movq	%r15, 128(%rsp)
	movq	%r8, 104(%rsp)
	vdivsd	%xmm0, %xmm7, %xmm7
	jmp	.L225
	.p2align 4,,10
	.p2align 3
.L302:
	vucomisd	%xmm4, %xmm0
	setnp	%r8b
	cmovne	%r10d, %r8d
	testb	%r8b, %r8b
	je	.L240
.L215:
	addq	%r12, %rax
	addq	%r12, %rdx
	addq	%r12, %rdi
	addq	$8, %rsi
	addq	144(%rsp), %rcx
	cmpq	128(%rsp), %rsi
	je	.L301
.L225:
	vmovsd	-8(%rdx), %xmm1
	movl	$0, %r10d
	vmovsd	-8(%rax), %xmm0
	vucomisd	%xmm4, %xmm1
	setnp	%r8b
	cmovne	%r10d, %r8d
	testb	%r8b, %r8b
	jne	.L302
.L240:
	vmulsd	%xmm0, %xmm7, %xmm6
	vmulsd	%xmm0, %xmm8, %xmm0
	vfmsub231sd	%xmm1, %xmm8, %xmm6
	vfmadd132sd	%xmm7, %xmm0, %xmm1
	cmpl	$2, 116(%rsp)
	je	.L217
	movq	80(%rsp), %r9
	movq	160(%rsp), %r10
	movq	136(%rsp), %r15
	leaq	(%r9,%rax), %r8
	movq	72(%rsp), %r9
	addq	%rdi, %r10
	cmpq	$16, %r8
	seta	%r8b
	addq	%rdi, %r9
	cmpq	$16, %r9
	seta	%r9b
	andl	%r9d, %r8d
	movq	120(%rsp), %r9
	addq	%rdi, %r9
	cmpq	%r9, %rdx
	setnb	%r9b
	cmpq	%r10, %rax
	setnb	%r13b
	orl	%r13d, %r9d
	leaq	32(%r15), %r13
	andl	%r9d, %r8d
	leaq	-32(%rdi), %r9
	cmpq	%r9, %r13
	setle	%r9b
	cmpq	%rdi, %r15
	setge	%r13b
	orl	%r13d, %r9d
	testb	%r9b, %r8b
	je	.L217
	movq	96(%rsp), %r8
	addq	$40, %r8
	cmpq	%r8, %rdx
	setnb	%r8b
	cmpq	%r10, 152(%rsp)
	setnb	%r9b
	orb	%r8b, %r9b
	je	.L217
	cmpl	$2, 64(%rsp)
	jbe	.L218
	movq	160(%rsp), %r10
	movq	152(%rsp), %r11
	vbroadcastsd	%xmm6, %ymm3
	xorl	%r8d, %r8d
	vbroadcastsd	%xmm1, %ymm2
	leaq	(%r10,%r15), %r9
	movq	104(%rsp), %r15
	.p2align 4
	.p2align 3
.L219:
	vmulpd	(%r11,%r8), %ymm2, %ymm11
	vmovupd	(%rdx,%r8), %ymm0
	vmovapd	%ymm11, %ymm10
	vfmsub231pd	(%r9,%r8), %ymm3, %ymm10
	vsubpd	%ymm10, %ymm0, %ymm0
	vmovupd	%ymm0, (%rdx,%r8)
	vmulpd	(%r9,%r8), %ymm2, %ymm13
	vmovupd	(%rax,%r8), %ymm0
	vmovapd	%ymm13, %ymm12
	vfmadd231pd	(%r11,%r8), %ymm3, %ymm12
	vsubpd	%ymm12, %ymm0, %ymm0
	vmovupd	%ymm0, (%rax,%r8)
	addq	$32, %r8
	cmpq	%r8, %r15
	jne	.L219
	movq	%r11, 152(%rsp)
	movq	%r15, 104(%rsp)
	testb	$3, 112(%rsp)
	je	.L224
	movl	36(%rsp), %r15d
	movl	52(%rsp), %r9d
	movl	%r15d, %r10d
	leal	(%r15,%r9), %r8d
	movl	32(%rsp), %r15d
	cmpl	$2, %r15d
	je	.L221
	subl	$1, %r15d
	movl	%r15d, 68(%rsp)
.L233:
	movq	88(%rsp), %r15
	movq	160(%rsp), %r13
	vmovddup	%xmm1, %xmm2
	vmovddup	%xmm6, %xmm0
	leaq	1(%rcx,%r15), %r9
	addq	%r10, %r9
	leaq	1(%r10,%r15), %r10
	salq	$3, %r9
	salq	$3, %r10
	leaq	0(%r13,%r9), %r11
	leaq	0(%r13,%r10), %r15
	movq	120(%rsp), %r13
	vmovupd	(%r11), %xmm3
	addq	%r13, %r10
	addq	%r13, %r9
	vmulpd	(%r10), %xmm2, %xmm9
	vfmsub231pd	(%r15), %xmm0, %xmm9
	vsubpd	%xmm9, %xmm3, %xmm3
	vmovupd	%xmm3, (%r11)
	vmulpd	(%r15), %xmm2, %xmm2
	vmovupd	(%r9), %xmm3
	vfmadd132pd	(%r10), %xmm2, %xmm0
	movl	68(%rsp), %r10d
	vsubpd	%xmm0, %xmm3, %xmm0
	vmovupd	%xmm0, (%r9)
	testb	$1, %r10b
	je	.L224
	andl	$-2, %r10d
	addl	%r10d, %r8d
.L221:
	movl	24(%rsp), %r15d
	leal	(%r15,%rcx), %r9d
	movq	160(%rsp), %r15
	addl	%r8d, %r9d
	addl	28(%rsp), %r8d
	movslq	%r9d, %r9
	movslq	%r8d, %r8
	salq	$3, %r9
	salq	$3, %r8
	leaq	(%r15,%r8), %r13
	leaq	(%r15,%r9), %r10
	movq	120(%rsp), %r15
	vmovsd	(%r10), %xmm0
	addq	%r15, %r8
	vmulsd	(%r8), %xmm1, %xmm2
	vfmsub231sd	0(%r13), %xmm6, %xmm2
	vsubsd	%xmm2, %xmm0, %xmm0
	vmovsd	%xmm0, (%r10)
	vmulsd	0(%r13), %xmm1, %xmm2
	vmovsd	(%r15,%r9), %xmm0
	vfmadd231sd	(%r8), %xmm6, %xmm2
	vsubsd	%xmm2, %xmm0, %xmm0
	vmovsd	%xmm0, (%r15,%r9)
.L224:
	vmulsd	(%r14), %xmm1, %xmm2
	vmovsd	8(%rbx,%rsi), %xmm0
	vfmsub231sd	(%rbx), %xmm6, %xmm2
	vsubsd	%xmm2, %xmm0, %xmm0
	vmovsd	%xmm0, 8(%rbx,%rsi)
	vmulsd	(%rbx), %xmm1, %xmm1
	vmovsd	8(%r14,%rsi), %xmm0
	vfmadd231sd	(%r14), %xmm6, %xmm1
	vsubsd	%xmm1, %xmm0, %xmm1
	vmovsd	%xmm1, 8(%r14,%rsi)
	jmp	.L215
	.p2align 4,,10
	.p2align 3
.L301:
	movq	-64(%rsp), %rax
	movq	152(%rsp), %r11
	addq	$8, %rbx
	movq	96(%rsp), %r10
	movl	12(%rsp), %edx
	movq	144(%rsp), %rsi
	movq	-56(%rsp), %rcx
	addq	%rax, %r11
	addq	$1, -24(%rsp)
	addq	%rax, %r10
	addq	%rsi, (%rsp)
	addq	%rsi, 40(%rsp)
	addq	$8, 16(%rsp)
	addq	%rax, 56(%rsp)
	addq	%rcx, 88(%rsp)
	addq	%rax, 136(%rsp)
	subl	$1, 112(%rsp)
	addq	%rax, -32(%rsp)
	addq	%rax, -8(%rsp)
	movl	%edx, 116(%rsp)
	jmp	.L200
	.p2align 4,,10
	.p2align 3
.L217:
	movq	160(%rsp), %r15
	movq	136(%rsp), %r10
	leaq	(%r15,%r10), %r8
	movq	88(%rsp), %r15
	movq	-16(%rsp), %r10
	leaq	(%r15,%r10), %r9
	movq	-96(%rsp), %r15
	leaq	(%r15,%r9,8), %r10
	movq	152(%rsp), %r9
	movq	104(%rsp), %r15
	movq	%r9, %r11
	.p2align 4
	.p2align 3
.L223:
	vmulsd	(%r9), %xmm1, %xmm2
	vmovsd	(%r8,%rcx,8), %xmm0
	vfmsub231sd	(%r8), %xmm6, %xmm2
	vsubsd	%xmm2, %xmm0, %xmm0
	vmovsd	%xmm0, (%r8,%rcx,8)
	vmulsd	(%r8), %xmm1, %xmm2
	vmovsd	(%r9,%rcx,8), %xmm0
	addq	$8, %r8
	vfmadd231sd	(%r9), %xmm6, %xmm2
	vsubsd	%xmm2, %xmm0, %xmm0
	vmovsd	%xmm0, (%r9,%rcx,8)
	addq	$8, %r9
	cmpq	%r8, %r10
	jne	.L223
	movq	%r11, 152(%rsp)
	movq	%r15, 104(%rsp)
	jmp	.L224
	.p2align 4,,10
	.p2align 3
.L300:
	movl	48(%rsp), %ecx
	imull	%edx, %ecx
	movl	%ecx, 104(%rsp)
	cmpl	$1, 116(%rsp)
	je	.L303
	movslq	104(%rsp), %rdi
	movq	-24(%rsp), %rcx
	movq	160(%rsp), %r13
	leaq	(%rdi,%rcx), %rsi
	movq	%rdi, 80(%rsp)
	leaq	32(,%rsi,8), %r8
	leaq	0(,%rsi,8), %rdi
	movq	%rsi, 96(%rsp)
	movq	120(%rsp), %rsi
	leaq	0(%r13,%r8), %rcx
	leaq	(%rsi,%r8), %r14
	movq	%rcx, 152(%rsp)
	leaq	(%rsi,%rdi), %rcx
	movq	%r14, 128(%rsp)
	movq	88(%rsp), %r14
	leaq	0(%r13,%rdi), %rsi
	leaq	0(,%r14,8), %r13
	movq	136(%rsp), %r14
	cmpq	%r8, %r13
	leaq	24(%r14), %r8
	setge	%r13b
	movq	-32(%rsp), %r14
	cmpq	%rdi, %r8
	setle	%dil
	orl	%r13d, %edi
	cmpq	152(%rsp), %rcx
	setnb	%r8b
	cmpq	128(%rsp), %rsi
	setnb	%r13b
	orl	%r13d, %r8d
	andl	%edi, %r8d
	cmpq	-8(%rsp), %r10
	setnb	%dil
	cmpq	%r14, 56(%rsp)
	setnb	%r13b
	orl	%r13d, %edi
	andl	%r8d, %edi
	cmpq	152(%rsp), %r10
	setnb	%r8b
	cmpq	%r14, %rsi
	setnb	%r13b
	orl	%r13d, %r8d
	testb	%r8b, %dil
	je	.L206
	cmpq	-8(%rsp), %rcx
	movq	56(%rsp), %r13
	setnb	%r8b
	cmpq	128(%rsp), %r13
	setnb	%dil
	orb	%r8b, %dil
	je	.L206
	movl	116(%rsp), %r8d
	cmpl	$2, 112(%rsp)
	jbe	.L237
	shrl	$2, %r8d
	xorl	%edi, %edi
	salq	$5, %r8
	.p2align 6
	.p2align 4
	.p2align 3
.L208:
	vmovupd	0(%r13,%rdi), %ymm0
	vmovupd	(%rsi,%rdi), %ymm1
	vmovupd	%ymm1, 0(%r13,%rdi)
	vmovupd	%ymm0, (%rsi,%rdi)
	vmovupd	(%r10,%rdi), %ymm0
	vmovupd	(%rcx,%rdi), %ymm1
	vmovupd	%ymm1, (%r10,%rdi)
	vmovupd	%ymm0, (%rcx,%rdi)
	addq	$32, %rdi
	cmpq	%r8, %rdi
	jne	.L208
	movl	116(%rsp), %edi
	testb	$3, %dil
	je	.L213
	movl	%edi, %ecx
	andl	$-4, %ecx
	subl	%ecx, %edi
	addl	%ecx, %r9d
	movl	%edi, %r8d
	cmpl	$1, %edi
	je	.L210
.L207:
	movq	96(%rsp), %rsi
	movq	160(%rsp), %r14
	addq	%rcx, %rsi
	addq	88(%rsp), %rcx
	salq	$3, %rsi
	salq	$3, %rcx
	leaq	(%r14,%rsi), %rdi
	leaq	(%r14,%rcx), %r13
	movq	120(%rsp), %r14
	vmovupd	0(%r13), %xmm0
	vmovupd	(%rdi), %xmm1
	vmovupd	%xmm1, 0(%r13)
	vmovupd	%xmm0, (%rdi)
	vmovupd	(%r14,%rcx), %xmm0
	vmovupd	(%r14,%rsi), %xmm1
	vmovupd	%xmm1, (%r14,%rcx)
	vmovupd	%xmm0, (%r14,%rsi)
	testb	$1, %r8b
	je	.L213
	movl	%r8d, %ecx
	andl	$-2, %ecx
	addl	%ecx, %r9d
.L210:
	movl	28(%rsp), %ecx
	movq	160(%rsp), %rsi
	addl	%r9d, %ecx
	movslq	%ecx, %rcx
	leaq	0(,%rcx,8), %r8
	movl	104(%rsp), %ecx
	leaq	(%rsi,%r8), %rdi
	addl	%r9d, %ecx
	vmovsd	(%rdi), %xmm0
	movslq	%ecx, %rcx
	salq	$3, %rcx
	vmovsd	(%rsi,%rcx), %xmm1
	vmovsd	%xmm1, (%rdi)
	movq	120(%rsp), %rdi
	vmovsd	%xmm0, (%rsi,%rcx)
	vmovsd	(%rdi,%r8), %xmm0
	vmovsd	(%rdi,%rcx), %xmm1
	vmovsd	%xmm1, (%rdi,%r8)
	vmovsd	%xmm0, (%rdi,%rcx)
.L213:
	movq	-40(%rsp), %rcx
	salq	$3, %rdx
	vmovsd	(%rbx), %xmm0
	movl	116(%rsp), %r14d
	vmovsd	(%rcx,%rdx), %xmm1
	vmovsd	%xmm1, (%rbx)
	vmovsd	%xmm0, (%rcx,%rdx)
	movq	16(%rsp), %rcx
	addq	-48(%rsp), %rdx
	vmovsd	(%rdx), %xmm1
	vmovsd	(%rcx), %xmm0
	vmovsd	%xmm1, (%rcx)
	vmovsd	%xmm0, (%rdx)
	cmpl	$1, %r14d
	jne	.L304
.L214:
	movl	%r15d, %edi
	movq	-40(%rsp), %rbx
	imull	%r15d, %eax
	xorl	%r9d, %r9d
	notl	%edi
	movl	%r15d, 152(%rsp)
	movslq	%edi, %rdi
	leaq	(%rbx,%r12), %rcx
	movq	-48(%rsp), %rbx
	leaq	0(,%rdi,8), %r13
	movq	144(%rsp), %rdi
	cltq
	leaq	(%rbx,%r12), %rdx
	movq	160(%rsp), %rbx
	addq	%rdi, %rax
	salq	$3, %rax
	leaq	-8(%rbx,%rax), %r11
	movq	120(%rsp), %rbx
	leaq	-8(%rbx,%rax), %r14
	movl	48(%rsp), %ebx
	imull	8(%rsp), %ebx
	.p2align 4
	.p2align 3
.L232:
	movq	%rdi, %r8
	vmovsd	-8(%rcx), %xmm2
	subq	$1, %rdi
	leal	1(%r9), %r10d
	vmovsd	-8(%rdx), %xmm1
	cmpl	%r8d, 152(%rsp)
	jle	.L226
	leal	-1(%r9), %eax
	movl	%r8d, %esi
	cmpl	$2, %eax
	jbe	.L238
	movslq	%ebx, %rax
	movl	%r9d, %r10d
	leaq	1(%rdi,%rax), %rsi
	movq	160(%rsp), %rax
	shrl	$2, %r10d
	salq	$3, %rsi
	salq	$5, %r10
	leaq	(%rax,%rsi), %r12
	addq	120(%rsp), %rsi
	xorl	%eax, %eax
	.p2align 4
	.p2align 3
.L228:
	vmovupd	(%r12,%rax), %ymm8
	vmovupd	(%rsi,%rax), %ymm0
	vmovupd	(%rdx,%rax), %ymm5
	vmovupd	(%rcx,%rax), %ymm7
	addq	$32, %rax
	vmulpd	%ymm5, %ymm0, %ymm4
	vmulpd	%ymm8, %ymm5, %ymm5
	vfmsub231pd	%ymm8, %ymm7, %ymm4
	vfmadd132pd	%ymm7, %ymm5, %ymm0
	vsubsd	%xmm4, %xmm2, %xmm2
	vunpckhpd	%xmm4, %xmm4, %xmm6
	vextractf128	$0x1, %ymm4, %xmm4
	vsubsd	%xmm0, %xmm1, %xmm3
	vunpckhpd	%xmm0, %xmm0, %xmm5
	vextractf128	$0x1, %ymm0, %xmm0
	vsubsd	%xmm6, %xmm2, %xmm2
	vsubsd	%xmm5, %xmm3, %xmm5
	vsubsd	%xmm4, %xmm2, %xmm2
	vunpckhpd	%xmm4, %xmm4, %xmm4
	vsubsd	%xmm0, %xmm5, %xmm5
	vunpckhpd	%xmm0, %xmm0, %xmm0
	vsubsd	%xmm4, %xmm2, %xmm2
	vsubsd	%xmm0, %xmm5, %xmm1
	cmpq	%rax, %r10
	jne	.L228
	leal	1(%r9), %r10d
	testb	$3, %r9b
	je	.L226
	movl	%r9d, %eax
	andl	$-4, %eax
	leal	(%rax,%r8), %esi
.L227:
	leal	1(%r9), %r10d
	movl	%r10d, %r12d
	subl	%eax, %r12d
	cmpl	$2, %r12d
	je	.L230
	movslq	%ebx, %r9
	leal	-1(%r12), %r15d
	leaq	1(%rdi,%r9), %r9
	addq	%rax, %r9
	addq	%r8, %rax
	movq	160(%rsp), %r8
	andl	$1, %r12d
	vmovupd	(%r8,%r9,8), %xmm7
	movq	-40(%rsp), %r8
	vmovupd	(%r8,%rax,8), %xmm6
	movq	120(%rsp), %r8
	vmovupd	(%r8,%r9,8), %xmm0
	movq	-48(%rsp), %r9
	vmovupd	(%r9,%rax,8), %xmm4
	vmulpd	%xmm4, %xmm0, %xmm3
	vmulpd	%xmm7, %xmm4, %xmm4
	vfmsub231pd	%xmm7, %xmm6, %xmm3
	vfmadd132pd	%xmm6, %xmm4, %xmm0
	vsubsd	%xmm3, %xmm2, %xmm5
	vunpckhpd	%xmm3, %xmm3, %xmm3
	vsubsd	%xmm0, %xmm1, %xmm1
	vunpckhpd	%xmm0, %xmm0, %xmm0
	vsubsd	%xmm3, %xmm5, %xmm2
	vsubsd	%xmm0, %xmm1, %xmm1
	jne	.L226
	andl	$-2, %r15d
	addl	%r15d, %esi
.L230:
	movq	160(%rsp), %r15
	leal	(%rsi,%rbx), %eax
	movslq	%esi, %rsi
	cltq
	vmovsd	(%r15,%rax,8), %xmm5
	movq	-40(%rsp), %r15
	vmovsd	(%r15,%rsi,8), %xmm6
	movq	120(%rsp), %r15
	vmovsd	(%r15,%rax,8), %xmm3
	movq	-48(%rsp), %rax
	vmovsd	(%rax,%rsi,8), %xmm0
	vmulsd	%xmm3, %xmm0, %xmm4
	vmulsd	%xmm6, %xmm3, %xmm3
	vfmsub231sd	%xmm5, %xmm6, %xmm4
	vfmadd132sd	%xmm5, %xmm3, %xmm0
	vsubsd	%xmm4, %xmm2, %xmm2
	vsubsd	%xmm0, %xmm1, %xmm1
.L226:
	vmovsd	(%r14), %xmm3
	vmovsd	(%r11), %xmm0
	movl	%r10d, %r9d
	addq	%r13, %r11
	movl	48(%rsp), %eax
	subq	$8, %rcx
	subq	$8, %rdx
	addq	%r13, %r14
	vmulsd	%xmm3, %xmm3, %xmm5
	vmulsd	%xmm1, %xmm3, %xmm4
	subl	%eax, %ebx
	vmulsd	%xmm2, %xmm3, %xmm3
	vfmadd231sd	%xmm0, %xmm0, %xmm5
	vfmadd231sd	%xmm2, %xmm0, %xmm4
	vfmsub132sd	%xmm1, %xmm3, %xmm0
	vdivsd	%xmm5, %xmm4, %xmm4
	vdivsd	%xmm5, %xmm0, %xmm0
	vmovsd	%xmm4, (%rcx)
	vmovsd	%xmm0, (%rdx)
	cmpl	%eax, %r10d
	jne	.L232
	vzeroupper
.L199:
	leaq	-40(%rbp), %rsp
	xorl	%eax, %eax
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	.cfi_remember_state
	.cfi_def_cfa 7, 8
	ret
.L218:
	.cfi_restore_state
	movl	12(%rsp), %r15d
	movl	52(%rsp), %r8d
	xorl	%r10d, %r10d
	movl	%r15d, 68(%rsp)
	jmp	.L233
.L303:
	movslq	%ecx, %rcx
	movq	%rcx, 80(%rsp)
.L206:
	movq	160(%rsp), %rsi
	movl	116(%rsp), %ecx
	addq	88(%rsp), %rcx
	movq	80(%rsp), %rdi
	leaq	(%rsi,%rcx,8), %r8
	movq	56(%rsp), %rcx
	movq	%r10, %rsi
	subq	40(%rsp), %rdi
	.p2align 6
	.p2align 4
	.p2align 3
.L212:
	vmovsd	(%rcx), %xmm0
	vmovsd	(%rcx,%rdi,8), %xmm1
	vmovsd	%xmm1, (%rcx)
	vmovsd	%xmm0, (%rcx,%rdi,8)
	vmovsd	(%rsi), %xmm0
	vmovsd	(%rsi,%rdi,8), %xmm1
	addq	$8, %rcx
	vmovsd	%xmm1, (%rsi)
	vmovsd	%xmm0, (%rsi,%rdi,8)
	addq	$8, %rsi
	cmpq	%r8, %rcx
	jne	.L212
	jmp	.L213
.L238:
	xorl	%eax, %eax
	jmp	.L227
.L237:
	xorl	%ecx, %ecx
	jmp	.L207
.L296:
	vzeroupper
	leaq	-40(%rbp), %rsp
	movl	$1, %eax
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE33:
	.size	csolve, .-csolve
	.p2align 4
	.type	mk, @function
mk:
.LFB34:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	pushq	%r12
	.cfi_offset 12, -24
	movq	%rdi, %r12
	pushq	%rbx
	.cfi_offset 3, -32
	movslq	(%rdi), %rbx
	movl	$64, %edi
	salq	$9, %rbx
	andq	$-32, %rsp
	movq	%rbx, %rsi
	call	aligned_alloc@PLT
	movq	%rax, %rdi
	testq	%rax, %rax
	je	.L305
	movq	%rbx, %rcx
	movq	%rbx, %rdx
	xorl	%esi, %esi
	call	__memset_chk@PLT
	movslq	16(%r12), %rcx
	movq	%rax, %rdi
	testl	%ecx, %ecx
	jle	.L305
	movslq	4(%r12), %rax
	movq	64(%r12), %rdx
	salq	$4, %rcx
	salq	$9, %rax
	addq	%rdx, %rcx
	addq	%rdi, %rax
	.p2align 4
	.p2align 3
.L307:
	vbroadcastsd	(%rdx), %ymm1
	vbroadcastsd	8(%rdx), %ymm0
	addq	$16, %rdx
	addq	$512, %rax
	vmovapd	%ymm1, -512(%rax)
	vmovapd	%ymm0, -256(%rax)
	vmovapd	%ymm1, -480(%rax)
	vmovapd	%ymm0, -224(%rax)
	vmovapd	%ymm1, -448(%rax)
	vmovapd	%ymm0, -192(%rax)
	vmovapd	%ymm1, -416(%rax)
	vmovapd	%ymm0, -160(%rax)
	vmovapd	%ymm1, -384(%rax)
	vmovapd	%ymm0, -128(%rax)
	vmovapd	%ymm1, -352(%rax)
	vmovapd	%ymm0, -96(%rax)
	vmovapd	%ymm1, -320(%rax)
	vmovapd	%ymm0, -64(%rax)
	vmovapd	%ymm1, -288(%rax)
	vmovapd	%ymm0, -32(%rax)
	cmpq	%rcx, %rdx
	jne	.L307
	vzeroupper
.L305:
	leaq	-16(%rbp), %rsp
	movq	%rdi, %rax
	popq	%rbx
	popq	%r12
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE34:
	.size	mk, .-mk
	.p2align 4
	.globl	ng_follow
	.type	ng_follow, @function
ng_follow:
.LFB36:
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
	subq	$4096, %rsp
	orq	$0, (%rsp)
	subq	$1152, %rsp
	.cfi_offset 15, -24
	.cfi_offset 14, -32
	.cfi_offset 13, -40
	.cfi_offset 12, -48
	.cfi_offset 3, -56
	movq	%rdi, 200(%rsp)
	movl	%esi, %ebx
	movl	%esi, 72(%rsp)
	movq	%rdx, 64(%rsp)
	movq	%rcx, (%rsp)
	movq	%r8, 144(%rsp)
	movl	%r9d, 180(%rsp)
	vmovsd	%xmm0, 128(%rsp)
	movq	%fs:40, %rax
	movq	%rax, 5240(%rsp)
	xorl	%eax, %eax
	call	mk
	testq	%rax, %rax
	je	.L429
	movq	%rax, %r15
	testl	%ebx, %ebx
	jle	.L423
	movq	200(%rsp), %rax
	movl	180(%rsp), %r12d
	movl	$0, 104(%rsp)
	movl	16(%rbp), %r13d
	movl	$0, 108(%rsp)
	movslq	8(%rax), %r10
	movl	12(%rax), %ebx
	xorl	%eax, %eax
	testl	%r12d, %r12d
	setne	%al
	testl	%r13d, %r13d
	movq	%r15, %r12
	movl	$0, 168(%rsp)
	movl	%eax, 96(%rsp)
	movl	%ebx, %eax
	movq	%r10, %rsi
	movq	%r10, %r13
	setg	103(%rsp)
	sall	$5, %eax
	movl	%eax, 48(%rsp)
	movl	%r10d, %eax
	salq	$9, %rsi
	sall	$5, %eax
	movl	%r10d, 228(%rsp)
	movl	%eax, 12(%rsp)
	movl	72(%rsp), %eax
	movl	%ebx, 136(%rsp)
	subl	$1, %eax
	movq	%rsi, 192(%rsp)
	andl	$-32, %eax
	addl	$32, %eax
	movl	%eax, 8(%rsp)
	leaq	(%r15,%rsi), %rax
	movq	%rax, 120(%rsp)
	movq	%r10, %rax
	salq	$6, %rax
	movq	%rax, 80(%rsp)
	movl	%ebx, %eax
	movq	%rax, 16(%rsp)
	addq	%r10, %rax
	salq	$9, %rax
	leaq	-248(%r15,%rax), %rax
	movq	%rax, 24(%rsp)
	leal	-1(%rbx), %eax
	movl	%eax, 52(%rsp)
	movslq	%ebx, %rax
	movq	%rax, 40(%rsp)
	salq	$3, %rax
	movq	%rax, 32(%rsp)
	leaq	256(%r15,%rsi), %rax
	leaq	0(,%r10,8), %r15
	movq	%rax, 88(%rsp)
	leaq	0(,%r10,4), %rax
	movq	%rax, 272(%rsp)
	leaq	5184(%rsp), %rax
	movq	%rax, 184(%rsp)
.L422:
	movl	$32, %eax
	movl	72(%rsp), %ebx
	subl	168(%rsp), %ebx
	cmpl	%eax, %ebx
	movl	%ebx, 76(%rsp)
	cmovle	%ebx, %eax
	movl	%eax, %r14d
	movq	184(%rsp), %rax
	cmpl	$8, %r14d
	jnb	.L587
.L316:
	testb	$4, %r14b
	je	.L319
	movl	$0, (%rax)
	addq	$4, %rax
.L319:
	testb	$2, %r14b
	je	.L320
	xorl	%r11d, %r11d
	addq	$2, %rax
	movw	%r11w, -2(%rax)
.L320:
	testb	$1, %r14b
	je	.L321
	movb	$0, (%rax)
.L321:
	movq	184(%rsp), %rcx
	movslq	%r14d, %rax
	movl	228(%rsp), %r10d
	movq	%rax, 240(%rsp)
	addq	%rcx, %rax
	movq	%rcx, %rbx
	movq	%rax, 112(%rsp)
	testl	%r10d, %r10d
	jle	.L588
	movq	%rcx, %rsi
	movl	104(%rsp), %edi
	movq	120(%rsp), %rcx
	vmovsd	.LC7(%rip), %xmm2
.L322:
	movslq	%edi, %rdx
	movq	%rcx, %rax
	subq	192(%rsp), %rax
	salq	$4, %rdx
	addq	64(%rsp), %rdx
.L329:
	vmovsd	(%rdx), %xmm0
	vmovsd	%xmm0, (%rax)
	vandpd	.LC5(%rip), %xmm0, %xmm0
	vmovsd	8(%rdx), %xmm1
	vucomisd	%xmm0, %xmm2
	vmovsd	%xmm1, 256(%rax)
	jb	.L326
	vandpd	.LC5(%rip), %xmm1, %xmm1
	vucomisd	%xmm1, %xmm2
	jnb	.L327
.L326:
	movb	$1, (%rsi)
.L327:
	addq	$512, %rax
	addq	$16, %rdx
	cmpq	%rax, %rcx
	jne	.L329
	addq	$8, %rcx
	addq	$1, %rsi
	addl	228(%rsp), %edi
	cmpq	112(%rsp), %rsi
	jne	.L322
.L325:
	movl	96(%rsp), %esi
	cmpl	%esi, 180(%rsp)
	jl	.L369
.L331:
	movl	180(%rsp), %r9d
	leal	-1(%r14), %eax
	movl	%eax, 140(%rsp)
	testl	%r9d, %r9d
	jne	.L432
	movq	88(%rsp), %rsi
	movl	136(%rsp), %r8d
	movq	80(%rsp), %rax
	addq	240(%rsp), %rax
	leaq	256(%r12,%rax,8), %r9
	movl	108(%rsp), %edi
	movq	%rsi, %rax
	testl	%r8d, %r8d
	jle	.L336
	movl	136(%rsp), %r10d
	movq	40(%rsp), %r11
	movq	144(%rsp), %r8
.L335:
	movslq	%edi, %rax
	leaq	(%r8,%rax,8), %rdx
	addq	%r11, %rax
	leaq	(%r8,%rax,8), %rcx
	movq	%rsi, %rax
	.p2align 6
	.p2align 4
	.p2align 3
.L353:
	vmovsd	(%rdx), %xmm0
	addq	$8, %rdx
	movq	$0x000000000, (%rax)
	addq	$512, %rax
	vmovsd	%xmm0, -768(%rax)
	cmpq	%rcx, %rdx
	jne	.L353
	addq	$8, %rsi
	addl	%r10d, %edi
	cmpq	%rsi, %r9
	jne	.L335
.L352:
	cmpl	$31, 140(%rsp)
	jne	.L354
.L592:
	vpxor	%xmm2, %xmm2, %xmm2
	vpcmpeqd	%ymm0, %ymm0, %ymm0
	vpcmpeqb	5184(%rsp), %ymm2, %ymm2
	vpabsb	%ymm0, %ymm0
	vpand	%ymm0, %ymm2, %ymm2
	vpmovzxbw	%xmm2, %ymm1
	vextracti128	$0x1, %ymm2, %xmm0
	vmovdqa	%ymm2, 5152(%rsp)
	vextracti128	$0x1, %ymm1, %xmm3
	vpmovzxbw	%xmm0, %ymm0
	vpmovzxwd	%xmm1, %ymm1
	vpmovzxwd	%xmm3, %ymm3
	vpaddd	%ymm1, %ymm3, %ymm3
	vpmovzxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpaddd	%ymm3, %ymm1, %ymm1
	vpmovzxwd	%xmm0, %ymm0
	vpaddd	%ymm1, %ymm0, %ymm0
	vextracti128	$0x1, %ymm0, %xmm1
	vpaddd	%xmm0, %xmm1, %xmm0
	vpsrldq	$8, %xmm0, %xmm1
	vpaddd	%xmm1, %xmm0, %xmm0
	vpsrldq	$4, %xmm0, %xmm1
	vpaddd	%xmm1, %xmm0, %xmm0
	vmovd	%xmm0, %eax
.L355:
	testl	%eax, %eax
	je	.L369
.L593:
	movl	$0, 224(%rsp)
	cmpb	$0, 103(%rsp)
	je	.L589
.L360:
	leaq	5152(%rsp), %rax
	movq	%rbx, 56(%rsp)
	xorl	%ebx, %ebx
	movq	%r12, %r11
	movq	%rax, 232(%rsp)
	movq	%r15, %r10
	movl	%r14d, %r12d
	vzeroupper
.L395:
	movq	200(%rsp), %rdi
	movq	%r11, %rsi
	movl	%r12d, %edx
	movq	%r11, 280(%rsp)
	movq	%r10, 216(%rsp)
	leaq	544(%rsp), %r14
	leaq	800(%rsp), %r15
	call	run
	movq	280(%rsp), %r11
	movq	%r14, 256(%rsp)
	movl	%ebx, 172(%rsp)
	movq	%r14, 160(%rsp)
	movq	%r11, %rbx
	movq	216(%rsp), %r14
	movq	%r11, 248(%rsp)
	movq	%r15, 264(%rsp)
	movq	$0, 280(%rsp)
	movl	%r12d, 176(%rsp)
	movq	%r15, 152(%rsp)
	jmp	.L386
	.p2align 4,,10
	.p2align 3
.L385:
	addq	$1, 280(%rsp)
	movq	240(%rsp), %rcx
	movq	280(%rsp), %rax
	addq	$8, 256(%rsp)
	addq	$8, 264(%rsp)
	addq	$8, 248(%rsp)
	cmpq	%rcx, %rax
	je	.L590
.L386:
	movq	232(%rsp), %rax
	movq	280(%rsp), %rdx
	cmpb	$0, (%rax,%rdx)
	je	.L385
	movl	228(%rsp), %ecx
	testl	%ecx, %ecx
	jle	.L371
	leaq	1056(%rsp), %rax
	movq	200(%rsp), %rcx
	movslq	%edx, %r9
	xorl	%r8d, %r8d
	movq	%rax, 216(%rsp)
	movq	%rax, %rdi
	leaq	32(%r9), %r10
	leaq	3104(%rsp), %rax
	movq	%rax, 208(%rsp)
	movq	72(%rcx), %r11
	movq	%rax, %rsi
	leaq	288(%rsp), %r12
	movq	80(%rcx), %rcx
	leaq	416(%rsp), %r15
	.p2align 4
	.p2align 3
.L377:
	movslq	(%r11,%r8,4), %rax
	testl	%eax, %eax
	js	.L440
	salq	$9, %rax
	addq	%rbx, %rax
	vmovsd	(%rax,%r9,8), %xmm1
	vmovsd	(%rax,%r10,8), %xmm0
	vxorpd	.LC3(%rip), %xmm1, %xmm1
	vxorpd	.LC3(%rip), %xmm0, %xmm0
.L372:
	vmovsd	%xmm1, (%r12,%r8,8)
	xorl	%edx, %edx
	vmovsd	%xmm0, (%r15,%r8,8)
	.p2align 6
	.p2align 4
	.p2align 3
.L376:
	movslq	(%rcx,%rdx,4), %rax
	testl	%eax, %eax
	js	.L373
	salq	$9, %rax
	addq	%rbx, %rax
	vmovsd	(%rax,%r10,8), %xmm0
	vmovsd	(%rax,%r9,8), %xmm1
	vmovsd	%xmm0, (%rsi,%rdx,8)
	vmovsd	%xmm1, (%rdi,%rdx,8)
	addq	$1, %rdx
	cmpq	%r13, %rdx
	jne	.L376
.L375:
	addq	$1, %r8
	addq	%r14, %rdi
	addq	%r14, %rsi
	addq	272(%rsp), %rcx
	cmpq	%r13, %r8
	jne	.L377
	movq	208(%rsp), %rdx
	movl	228(%rsp), %edi
	movq	%r15, %r8
	movq	%r12, %rcx
	movq	216(%rsp), %rsi
	call	csolve
	vmovsd	.LC11(%rip), %xmm4
	testl	%eax, %eax
	jne	.L591
	movq	248(%rsp), %rax
	movq	192(%rsp), %rsi
	vxorpd	%xmm6, %xmm6, %xmm6
	vmovapd	%xmm6, %xmm5
	leaq	(%rax,%rsi), %rdx
	.p2align 4
	.p2align 3
.L384:
	vmovsd	(%r15), %xmm3
	vaddsd	256(%rax), %xmm3, %xmm2
	addq	$8, %r12
	addq	$8, %r15
	vmovsd	-8(%r12), %xmm1
	vaddsd	(%rax), %xmm1, %xmm0
	addq	$512, %rax
	vmulsd	%xmm3, %xmm3, %xmm3
	vmovsd	%xmm2, -256(%rax)
	vmulsd	%xmm2, %xmm2, %xmm2
	vmovsd	%xmm0, -512(%rax)
	vfmadd132sd	%xmm1, %xmm3, %xmm1
	vfmadd132sd	%xmm0, %xmm2, %xmm0
	vsqrtsd	%xmm1, %xmm1, %xmm1
	vsqrtsd	%xmm0, %xmm0, %xmm0
	vcmpnlesd	%xmm5, %xmm1, %xmm2
	vblendvpd	%xmm2, %xmm1, %xmm5, %xmm2
	vcmpnlesd	%xmm6, %xmm0, %xmm1
	vmovapd	%xmm2, %xmm5
	vblendvpd	%xmm1, %xmm0, %xmm6, %xmm1
	vmovapd	%xmm1, %xmm6
	cmpq	%rdx, %rax
	jne	.L384
.L426:
	movq	256(%rsp), %rax
	vmovsd	%xmm5, (%rax)
	movq	264(%rsp), %rax
	vmovsd	%xmm6, (%rax)
	jmp	.L385
.L336:
	leaq	8(%rax), %rdx
	cmpq	%rdx, %r9
	je	.L352
	addq	$16, %rax
	cmpq	%rax, %r9
	jne	.L336
	cmpl	$31, 140(%rsp)
	je	.L592
.L354:
	cmpl	$14, 140(%rsp)
	jbe	.L436
	vpxor	%xmm1, %xmm1, %xmm1
	vpcmpeqd	%xmm0, %xmm0, %xmm0
	vpcmpeqb	5184(%rsp), %xmm1, %xmm1
	vpabsb	%xmm0, %xmm0
	vpand	%xmm0, %xmm1, %xmm1
	vpmovzxbw	%xmm1, %xmm3
	vpsrldq	$8, %xmm1, %xmm0
	vmovdqa	%xmm1, 5152(%rsp)
	vpsrldq	$8, %xmm3, %xmm2
	vpmovzxbw	%xmm0, %xmm0
	vpmovzxwd	%xmm3, %xmm3
	vpmovzxwd	%xmm2, %xmm2
	vpaddd	%xmm3, %xmm2, %xmm2
	vpmovzxwd	%xmm0, %xmm3
	vpsrldq	$8, %xmm0, %xmm0
	vpaddd	%xmm2, %xmm3, %xmm2
	vpmovzxwd	%xmm0, %xmm0
	vpaddd	%xmm2, %xmm0, %xmm0
	vpsrldq	$8, %xmm0, %xmm1
	vpaddd	%xmm1, %xmm0, %xmm1
	vpsrldq	$4, %xmm1, %xmm2
	vpaddd	%xmm2, %xmm1, %xmm1
	vmovd	%xmm1, %eax
	cmpl	$16, 76(%rsp)
	je	.L355
	vmovdqa	%xmm0, %xmm3
	vpsrldq	$8, %xmm0, %xmm0
	movl	$16, %esi
	movl	$16, %edx
	vpaddd	%xmm0, %xmm3, %xmm3
.L356:
	movl	%r14d, %edi
	subl	%esi, %edi
	leal	-1(%rdi), %ecx
	cmpl	$6, %ecx
	jbe	.L358
	vmovq	5184(%rsp,%rsi), %xmm0
	vpxor	%xmm1, %xmm1, %xmm1
	vpcmpeqb	%xmm1, %xmm0, %xmm0
	vmovq	.LC10(%rip), %xmm1
	vpand	%xmm1, %xmm0, %xmm0
	vpmovzxbw	%xmm0, %xmm2
	vpsrlq	$32, %xmm0, %xmm1
	vmovq	%xmm0, 5152(%rsp,%rsi)
	vpmovzxwd	%xmm2, %xmm4
	vpsrlq	$32, %xmm2, %xmm2
	vpmovzxbw	%xmm1, %xmm1
	vpaddd	%xmm3, %xmm4, %xmm3
	vpmovzxwd	%xmm2, %xmm2
	vpaddd	%xmm3, %xmm2, %xmm2
	vpmovzxwd	%xmm1, %xmm3
	vpsrlq	$32, %xmm1, %xmm1
	vpmovzxwd	%xmm1, %xmm1
	vpaddd	%xmm2, %xmm3, %xmm2
	vpaddd	%xmm2, %xmm1, %xmm1
	vpsrlq	$32, %xmm1, %xmm0
	vpaddd	%xmm0, %xmm1, %xmm1
	vmovd	%xmm1, %eax
	testb	$7, %dil
	je	.L355
	movl	%edi, %ecx
	andl	$-8, %ecx
	addl	%ecx, %edx
.L358:
	movslq	%edx, %rsi
	cmpb	$0, 5184(%rsp,%rsi)
	sete	%cl
	movb	%cl, 5152(%rsp,%rsi)
	movzbl	%cl, %ecx
	addl	%ecx, %eax
	leal	1(%rdx), %ecx
	cmpl	%ecx, %r14d
	jle	.L355
	movslq	%ecx, %rcx
	cmpb	$0, 5184(%rsp,%rcx)
	sete	%sil
	movb	%sil, 5152(%rsp,%rcx)
	movzbl	%sil, %esi
	leal	2(%rdx), %ecx
	addl	%esi, %eax
	cmpl	%ecx, %r14d
	jle	.L355
	movslq	%ecx, %rcx
	cmpb	$0, 5184(%rsp,%rcx)
	sete	%sil
	movb	%sil, 5152(%rsp,%rcx)
	movzbl	%sil, %esi
	leal	3(%rdx), %ecx
	addl	%esi, %eax
	cmpl	%ecx, %r14d
	jle	.L355
	movslq	%ecx, %rcx
	cmpb	$0, 5184(%rsp,%rcx)
	sete	%sil
	movb	%sil, 5152(%rsp,%rcx)
	movzbl	%sil, %esi
	leal	4(%rdx), %ecx
	addl	%esi, %eax
	cmpl	%ecx, %r14d
	jle	.L355
	movslq	%ecx, %rcx
	cmpb	$0, 5184(%rsp,%rcx)
	sete	%sil
	movb	%sil, 5152(%rsp,%rcx)
	movzbl	%sil, %esi
	leal	5(%rdx), %ecx
	addl	%esi, %eax
	cmpl	%ecx, %r14d
	jle	.L355
	movslq	%ecx, %rcx
	cmpb	$0, 5184(%rsp,%rcx)
	sete	%sil
	addl	$6, %edx
	movb	%sil, 5152(%rsp,%rcx)
	movzbl	%sil, %esi
	addl	%esi, %eax
	cmpl	%edx, %r14d
	jle	.L355
	movslq	%edx, %rdx
	cmpb	$0, 5184(%rsp,%rdx)
	sete	%cl
	movb	%cl, 5152(%rsp,%rdx)
	movzbl	%cl, %ecx
	addl	%ecx, %eax
	testl	%eax, %eax
	jne	.L593
.L369:
	movl	228(%rsp), %esi
	movq	120(%rsp), %rdx
	movl	104(%rsp), %ecx
	testl	%esi, %esi
	jle	.L333
	movl	%esi, %eax
	vmovddup	.LC11(%rip), %xmm2
	movq	64(%rsp), %r8
	vbroadcastsd	.LC11(%rip), %ymm0
	shrl	%eax
	salq	$5, %rax
	movq	%rax, %rdi
.L332:
	cmpb	$0, (%rbx)
	je	.L420
	cmpl	$1, %esi
	je	.L441
	movslq	%ecx, %rax
	salq	$4, %rax
	addq	%r8, %rax
	leaq	(%rdi,%rax), %r9
	testb	$32, %dil
	je	.L416
	vmovupd	%ymm0, (%rax)
	addq	$32, %rax
	cmpq	%rax, %r9
	je	.L566
.L416:
	vmovupd	%ymm0, (%rax)
	addq	$64, %rax
	vmovupd	%ymm0, -32(%rax)
	cmpq	%rax, %r9
	jne	.L416
.L566:
	testb	$1, %sil
	je	.L419
	movl	%esi, %eax
	andl	$-2, %eax
.L415:
	addl	%ecx, %eax
	addl	%eax, %eax
	cltq
	vmovupd	%xmm2, (%r8,%rax,8)
.L419:
	addq	$1, %rbx
	addl	%esi, %ecx
	addq	$8, %rdx
	cmpq	112(%rsp), %rbx
	jne	.L332
.L333:
	addl	$32, 168(%rsp)
	movl	48(%rsp), %esi
	movl	12(%rsp), %ecx
	addl	%esi, 108(%rsp)
	addl	%ecx, 104(%rsp)
	movl	168(%rsp), %eax
	cmpl	8(%rsp), %eax
	jne	.L422
	movq	%r12, %r15
	vzeroupper
.L423:
	movq	%r15, %rdi
	call	free@PLT
	xorl	%eax, %eax
.L313:
	movq	5240(%rsp), %rdx
	subq	%fs:40, %rdx
	jne	.L594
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
.L373:
	.cfi_restore_state
	movq	$0x000000000, (%rdi,%rdx,8)
	movq	$0x000000000, (%rsi,%rdx,8)
	addq	$1, %rdx
	cmpq	%r13, %rdx
	jne	.L376
	jmp	.L375
	.p2align 4,,10
	.p2align 3
.L440:
	vxorpd	%xmm1, %xmm1, %xmm1
	vmovapd	%xmm1, %xmm0
	jmp	.L372
.L591:
	movq	256(%rsp), %rax
	movl	228(%rsp), %edi
	vmovsd	%xmm4, (%rax)
	movq	264(%rsp), %rax
	vmovsd	%xmm4, (%rax)
	movq	248(%rsp), %rax
	vmovsd	%xmm4, 256(%rax)
	vmovsd	%xmm4, (%rax)
	cmpl	$1, %edi
	je	.L385
	vmovsd	%xmm4, 768(%rax)
	vmovsd	%xmm4, 512(%rax)
	cmpl	$2, %edi
	je	.L385
	vmovsd	%xmm4, 1280(%rax)
	vmovsd	%xmm4, 1024(%rax)
	cmpl	$3, %edi
	je	.L385
	vmovsd	%xmm4, 1792(%rax)
	vmovsd	%xmm4, 1536(%rax)
	cmpl	$4, %edi
	je	.L385
	vmovsd	%xmm4, 2304(%rax)
	vmovsd	%xmm4, 2048(%rax)
	cmpl	$5, %edi
	je	.L385
	vmovsd	%xmm4, 2816(%rax)
	vmovsd	%xmm4, 2560(%rax)
	cmpl	$6, %edi
	je	.L385
	vmovsd	%xmm4, 3328(%rax)
	vmovsd	%xmm4, 3072(%rax)
	cmpl	$7, %edi
	je	.L385
	vmovsd	%xmm4, 3840(%rax)
	vmovsd	%xmm4, 3584(%rax)
	cmpl	$8, %edi
	je	.L385
	vmovsd	%xmm4, 4352(%rax)
	vmovsd	%xmm4, 4096(%rax)
	cmpl	$9, %edi
	je	.L385
	vmovsd	%xmm4, 4864(%rax)
	vmovsd	%xmm4, 4608(%rax)
	cmpl	$10, %edi
	je	.L385
	vmovsd	%xmm4, 5376(%rax)
	vmovsd	%xmm4, 5120(%rax)
	cmpl	$11, %edi
	je	.L385
	vmovsd	%xmm4, 5888(%rax)
	vmovsd	%xmm4, 5632(%rax)
	cmpl	$12, %edi
	je	.L385
	vmovsd	%xmm4, 6400(%rax)
	vmovsd	%xmm4, 6144(%rax)
	cmpl	$13, %edi
	je	.L385
	vmovsd	%xmm4, 6912(%rax)
	vmovsd	%xmm4, 6656(%rax)
	cmpl	$14, %edi
	je	.L385
	vmovsd	%xmm4, 7424(%rax)
	vmovsd	%xmm4, 7168(%rax)
	cmpl	$16, %edi
	jne	.L385
	vmovsd	%xmm4, 7936(%rax)
	vmovsd	%xmm4, 7680(%rax)
	jmp	.L385
.L590:
	movq	232(%rsp), %rsi
	movq	%r14, %r10
	movq	%rbx, %r11
	movl	176(%rsp), %r12d
	movq	152(%rsp), %r15
	movq	160(%rsp), %r14
	movq	%rsi, %rax
	movl	172(%rsp), %ebx
	addq	%rcx, %rsi
	xorl	%ecx, %ecx
	movq	184(%rsp), %rdx
	vmovsd	.LC7(%rip), %xmm2
	jmp	.L394
.L596:
	vmovsd	(%r15), %xmm1
	vandpd	.LC5(%rip), %xmm1, %xmm3
	vucomisd	%xmm3, %xmm2
	jb	.L388
	vmaxsd	.LC12(%rip), %xmm1, %xmm1
	vmulsd	128(%rsp), %xmm1, %xmm1
	vcomisd	%xmm0, %xmm1
	jbe	.L562
	movb	$0, (%rax)
	.p2align 5
	.p2align 4
	.p2align 3
.L391:
	addq	$1, %rax
	addq	$8, %r15
	addq	$8, %r14
	addq	$1, %rdx
	cmpq	%rsi, %rax
	je	.L595
.L394:
	cmpb	$0, (%rax)
	je	.L391
	vmovsd	(%r14), %xmm0
	vandpd	.LC5(%rip), %xmm0, %xmm1
	vucomisd	%xmm1, %xmm2
	jnb	.L596
.L388:
	movb	$1, (%rdx)
	movb	$0, (%rax)
	jmp	.L391
.L595:
	addl	$1, %ebx
	cmpl	%ebx, 16(%rbp)
	jle	.L572
	testl	%ecx, %ecx
	jne	.L395
	movq	56(%rsp), %rbx
	movl	%r12d, %r14d
	movq	%r10, %r15
	movq	%r11, %r12
.L414:
	addl	$1, 224(%rsp)
	movl	224(%rsp), %eax
	cmpl	%eax, 180(%rsp)
	jl	.L369
.L334:
	movl	136(%rsp), %esi
	testl	%esi, %esi
	jle	.L434
.L598:
	vxorpd	%xmm7, %xmm7, %xmm7
	movq	24(%rsp), %rax
	vcvtsi2sdl	224(%rsp), %xmm7, %xmm1
	vcvtsi2sdl	180(%rsp), %xmm7, %xmm0
	vdivsd	%xmm0, %xmm1, %xmm1
	movl	108(%rsp), %r8d
	movq	%rbx, 232(%rsp)
	movl	%esi, %ebx
	movq	%rax, 280(%rsp)
	movq	80(%rsp), %rax
	xorl	%r10d, %r10d
	movq	%r15, 216(%rsp)
	movq	120(%rsp), %r11
	movslq	%r8d, %rdi
	addq	$32, %rax
	movl	%r14d, 248(%rsp)
	movq	(%rsp), %r15
	movq	%rax, 256(%rsp)
	movl	%esi, %eax
	movl	$0, 264(%rsp)
	shrl	$2, %eax
	salq	$5, %rax
	movq	%rax, %r9
	vmovddup	%xmm1, %xmm3
	vbroadcastsd	%xmm1, %ymm2
	cmpl	$1, %ebx
	je	.L347
.L560:
	movq	16(%rsp), %rax
	leaq	0(,%rdi,8), %rsi
	leaq	(%r15,%rsi), %r14
	addq	144(%rsp), %rsi
	addq	%rdi, %rax
	leaq	0(,%rax,8), %rcx
	leaq	(%r15,%rcx), %rax
	cmpq	%rax, %r11
	setnb	%dl
	cmpq	280(%rsp), %r14
	setnb	%al
	orb	%dl, %al
	je	.L347
	addq	144(%rsp), %rcx
	cmpq	%rcx, %r11
	setnb	%dl
	cmpq	280(%rsp), %rsi
	setnb	%al
	orb	%dl, %al
	je	.L347
	cmpl	$2, 52(%rsp)
	jbe	.L435
	leaq	256(%r11), %rdx
	movq	%r11, %rax
	xorl	%ecx, %ecx
	.p2align 4
	.p2align 3
.L341:
	vmovupd	(%r14,%rcx), %ymm7
	vmovupd	(%rsi,%rcx), %ymm0
	addq	$32, %rcx
	addq	$2048, %rax
	addq	$2048, %rdx
	vsubpd	%ymm7, %ymm0, %ymm0
	vfmadd132pd	%ymm2, %ymm7, %ymm0
	vmovlpd	%xmm0, -2048(%rax)
	vmovhpd	%xmm0, -1536(%rax)
	vextractf128	$0x1, %ymm0, %xmm0
	vmovlpd	%xmm0, -1024(%rax)
	vmovhpd	%xmm0, -512(%rax)
	movq	$0x000000000, -2048(%rdx)
	movq	$0x000000000, -1536(%rdx)
	movq	$0x000000000, -1024(%rdx)
	movq	$0x000000000, -512(%rdx)
	cmpq	%r9, %rcx
	jne	.L341
	movl	%ebx, %eax
	andl	$-4, %eax
	movl	%eax, %edx
	cmpl	%ebx, %eax
	je	.L346
	movl	%ebx, %ecx
	movq	144(%rsp), %rsi
	subl	%eax, %ecx
	cmpl	$1, %ecx
	je	.L343
.L340:
	leaq	(%rdx,%r13), %rsi
	addq	%rdx, %rdi
	salq	$6, %rdx
	salq	$6, %rsi
	vmovupd	(%r15,%rdi,8), %xmm4
	leaq	(%rsi,%r10), %r14
	movq	256(%rsp), %rsi
	addq	%r10, %rsi
	addq	%rdx, %rsi
	leaq	(%r12,%rsi,8), %rdx
	movq	144(%rsp), %rsi
	vmovupd	(%rsi,%rdi,8), %xmm0
	vsubpd	%xmm4, %xmm0, %xmm0
	vfmadd132pd	%xmm3, %xmm4, %xmm0
	vmovlpd	%xmm0, (%r12,%r14,8)
	vmovhpd	%xmm0, 512(%r12,%r14,8)
	movq	$0x000000000, (%rdx)
	movq	$0x000000000, 512(%rdx)
	testb	$1, %cl
	je	.L346
	andl	$-2, %ecx
	addl	%ecx, %eax
.L343:
	leal	(%r8,%rax), %edx
	addl	228(%rsp), %eax
	movslq	264(%rsp), %rcx
	movslq	%edx, %rdx
	cltq
	vmovsd	(%r15,%rdx,8), %xmm4
	vmovsd	(%rsi,%rdx,8), %xmm0
	salq	$9, %rax
	addq	%r12, %rax
	movq	$0x000000000, 256(%rax,%rcx,8)
	vsubsd	%xmm4, %xmm0, %xmm0
	vfmadd132sd	%xmm1, %xmm4, %xmm0
	vmovsd	%xmm0, (%rax,%rcx,8)
.L346:
	addq	$1, %r10
	cmpq	240(%rsp), %r10
	je	.L569
.L597:
	addl	%ebx, %r8d
	movl	%r10d, 264(%rsp)
	addq	$8, %r11
	addq	$8, 280(%rsp)
	movslq	%r8d, %rdi
	cmpl	$1, %ebx
	jne	.L560
.L347:
	leaq	0(,%rdi,8), %rcx
	movq	32(%rsp), %rdi
	movq	%r11, %rdx
	xorl	%eax, %eax
	leaq	(%r15,%rcx), %rsi
	addq	144(%rsp), %rcx
.L345:
	vmovsd	(%rsi,%rax), %xmm7
	vmovsd	(%rcx,%rax), %xmm0
	addq	$8, %rax
	movq	$0x000000000, 256(%rdx)
	addq	$512, %rdx
	vsubsd	%xmm7, %xmm0, %xmm0
	vfmadd132sd	%xmm1, %xmm7, %xmm0
	vmovsd	%xmm0, -512(%rdx)
	cmpq	%rdi, %rax
	jne	.L345
	addq	$1, %r10
	cmpq	240(%rsp), %r10
	jne	.L597
.L569:
	movl	248(%rsp), %r14d
	movq	232(%rsp), %rbx
	movq	216(%rsp), %r15
.L339:
	cmpl	$31, 140(%rsp)
	jne	.L350
	vpxor	%xmm2, %xmm2, %xmm2
	vpcmpeqd	%ymm0, %ymm0, %ymm0
	vpcmpeqb	5184(%rsp), %ymm2, %ymm2
	vpabsb	%ymm0, %ymm0
	vpand	%ymm0, %ymm2, %ymm2
	vpmovzxbw	%xmm2, %ymm1
	vextracti128	$0x1, %ymm2, %xmm0
	vmovdqa	%ymm2, 5152(%rsp)
	vpmovzxwd	%xmm1, %ymm3
	vextracti128	$0x1, %ymm1, %xmm1
	vpmovzxbw	%xmm0, %ymm0
	vpmovzxwd	%xmm1, %ymm1
	vpaddd	%ymm1, %ymm3, %ymm3
	vpmovzxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpaddd	%ymm3, %ymm1, %ymm1
	vpmovzxwd	%xmm0, %ymm0
	vpaddd	%ymm1, %ymm0, %ymm0
	vextracti128	$0x1, %ymm0, %xmm1
	vpaddd	%xmm0, %xmm1, %xmm0
	vpsrldq	$8, %xmm0, %xmm1
	vpaddd	%xmm1, %xmm0, %xmm0
	vpsrldq	$4, %xmm0, %xmm1
	vpaddd	%xmm1, %xmm0, %xmm0
	vmovd	%xmm0, %ecx
.L351:
	testl	%ecx, %ecx
	je	.L414
	cmpb	$0, 103(%rsp)
	jne	.L360
	testl	%ecx, %ecx
	je	.L414
.L368:
	movq	200(%rsp), %rdi
	movq	%r12, %rsi
	movl	%r14d, %edx
	vzeroupper
	call	run
	vmovsd	.LC13(%rip), %xmm4
	xorl	%r9d, %r9d
	movq	240(%rsp), %rsi
	leaq	5152(%rsp), %rdi
	vxorpd	%xmm3, %xmm3, %xmm3
	jmp	.L413
.L397:
	addq	$1, %r9
	cmpq	%rsi, %r9
	je	.L414
.L413:
	cmpb	$0, (%rdi,%r9)
	je	.L397
	movl	228(%rsp), %eax
	testl	%eax, %eax
	jle	.L398
	movq	200(%rsp), %rax
	movslq	%r9d, %rcx
	movq	72(%rax), %r10
	movq	272(%rsp), %rax
	leaq	(%rax,%r10), %r8
.L399:
	movq	%r10, %rdx
	vxorpd	%xmm0, %xmm0, %xmm0
	leaq	32(%rcx), %r11
.L408:
	movslq	(%rdx), %rax
	testl	%eax, %eax
	js	.L403
	salq	$9, %rax
	addq	$4, %rdx
	addq	%r12, %rax
	vmovsd	(%rax,%r11,8), %xmm2
	vmovsd	(%rax,%rcx,8), %xmm1
	vmulsd	%xmm2, %xmm2, %xmm2
	vfmadd132sd	%xmm1, %xmm2, %xmm1
	vsqrtsd	%xmm1, %xmm1, %xmm1
	vcmpnlesd	%xmm0, %xmm1, %xmm2
	vblendvpd	%xmm2, %xmm1, %xmm0, %xmm2
	vmovapd	%xmm2, %xmm0
	cmpq	%rdx, %r8
	jne	.L408
.L407:
	vcomisd	%xmm0, %xmm4
	ja	.L584
	movq	184(%rsp), %rax
	movb	$1, (%rax,%r9)
.L584:
	addq	$1, %r9
	cmpq	%rsi, %r9
	je	.L414
	cmpb	$0, (%rdi,%r9)
	je	.L397
	movslq	%r9d, %rcx
	jmp	.L399
.L562:
	addl	$1, %ecx
	jmp	.L391
.L371:
	movl	228(%rsp), %edi
	leaq	3104(%rsp), %rdx
	leaq	1056(%rsp), %rsi
	leaq	416(%rsp), %r8
	leaq	288(%rsp), %rcx
	call	csolve
	testl	%eax, %eax
	jne	.L425
	vxorpd	%xmm6, %xmm6, %xmm6
	vmovapd	%xmm6, %xmm5
	jmp	.L426
.L425:
	vmovsd	.LC11(%rip), %xmm0
	movq	256(%rsp), %rax
	vmovsd	%xmm0, (%rax)
	movq	264(%rsp), %rax
	vmovsd	%xmm0, (%rax)
	jmp	.L385
.L350:
	cmpl	$14, 140(%rsp)
	jbe	.L437
	vpxor	%xmm1, %xmm1, %xmm1
	vpcmpeqd	%xmm0, %xmm0, %xmm0
	vpcmpeqb	5184(%rsp), %xmm1, %xmm1
	vpabsb	%xmm0, %xmm0
	vpand	%xmm0, %xmm1, %xmm1
	vpmovzxbw	%xmm1, %xmm2
	vpsrldq	$8, %xmm1, %xmm0
	vmovdqa	%xmm1, 5152(%rsp)
	vpmovzxwd	%xmm2, %xmm3
	vpsrldq	$8, %xmm2, %xmm2
	vpmovzxbw	%xmm0, %xmm0
	vpmovzxwd	%xmm2, %xmm2
	vpaddd	%xmm2, %xmm3, %xmm3
	vpmovzxwd	%xmm0, %xmm2
	vpsrldq	$8, %xmm0, %xmm0
	vpaddd	%xmm3, %xmm2, %xmm2
	vpmovzxwd	%xmm0, %xmm0
	vpaddd	%xmm2, %xmm0, %xmm0
	vpsrldq	$8, %xmm0, %xmm1
	vpaddd	%xmm1, %xmm0, %xmm1
	vpsrldq	$4, %xmm1, %xmm2
	vpaddd	%xmm2, %xmm1, %xmm1
	vmovd	%xmm1, %ecx
	cmpl	$16, 76(%rsp)
	je	.L351
	vmovdqa	%xmm0, %xmm3
	vpsrldq	$8, %xmm0, %xmm0
	movl	$16, %esi
	movl	$16, %eax
	vpaddd	%xmm0, %xmm3, %xmm3
.L363:
	movl	%r14d, %edi
	subl	%esi, %edi
	leal	-1(%rdi), %edx
	cmpl	$6, %edx
	jbe	.L365
	vmovq	5184(%rsp,%rsi), %xmm0
	vpxor	%xmm1, %xmm1, %xmm1
	vpcmpeqb	%xmm1, %xmm0, %xmm0
	vmovq	.LC10(%rip), %xmm1
	vpand	%xmm1, %xmm0, %xmm0
	vpmovzxbw	%xmm0, %xmm2
	vpsrlq	$32, %xmm0, %xmm1
	vmovq	%xmm0, 5152(%rsp,%rsi)
	vpmovzxwd	%xmm2, %xmm4
	vpsrlq	$32, %xmm2, %xmm2
	vpmovzxbw	%xmm1, %xmm1
	vpaddd	%xmm3, %xmm4, %xmm3
	vpmovzxwd	%xmm2, %xmm2
	vpaddd	%xmm3, %xmm2, %xmm2
	vpmovzxwd	%xmm1, %xmm3
	vpsrlq	$32, %xmm1, %xmm1
	vpmovzxwd	%xmm1, %xmm1
	vpaddd	%xmm2, %xmm3, %xmm2
	vpaddd	%xmm2, %xmm1, %xmm1
	vpsrlq	$32, %xmm1, %xmm0
	vpaddd	%xmm0, %xmm1, %xmm1
	vmovd	%xmm1, %ecx
	testb	$7, %dil
	je	.L351
	andl	$-8, %edi
	addl	%edi, %eax
.L365:
	movslq	%eax, %rsi
	cmpb	$0, 5184(%rsp,%rsi)
	sete	%dl
	movb	%dl, 5152(%rsp,%rsi)
	movzbl	%dl, %edx
	addl	%edx, %ecx
	leal	1(%rax), %edx
	cmpl	%edx, %r14d
	jle	.L351
	movslq	%edx, %rdx
	cmpb	$0, 5184(%rsp,%rdx)
	sete	%sil
	movb	%sil, 5152(%rsp,%rdx)
	movzbl	%sil, %esi
	leal	2(%rax), %edx
	addl	%esi, %ecx
	cmpl	%edx, %r14d
	jle	.L351
	movslq	%edx, %rdx
	cmpb	$0, 5184(%rsp,%rdx)
	sete	%sil
	movb	%sil, 5152(%rsp,%rdx)
	movzbl	%sil, %esi
	leal	3(%rax), %edx
	addl	%esi, %ecx
	cmpl	%edx, %r14d
	jle	.L351
	movslq	%edx, %rdx
	cmpb	$0, 5184(%rsp,%rdx)
	sete	%sil
	movb	%sil, 5152(%rsp,%rdx)
	movzbl	%sil, %esi
	leal	4(%rax), %edx
	addl	%esi, %ecx
	cmpl	%edx, %r14d
	jle	.L351
	movslq	%edx, %rdx
	cmpb	$0, 5184(%rsp,%rdx)
	sete	%sil
	movb	%sil, 5152(%rsp,%rdx)
	movzbl	%sil, %esi
	leal	5(%rax), %edx
	addl	%esi, %ecx
	cmpl	%edx, %r14d
	jle	.L351
	movslq	%edx, %rdx
	cmpb	$0, 5184(%rsp,%rdx)
	sete	%sil
	addl	$6, %eax
	movb	%sil, 5152(%rsp,%rdx)
	movzbl	%sil, %esi
	addl	%esi, %ecx
	cmpl	%eax, %r14d
	jle	.L351
	cltq
	cmpb	$0, 5184(%rsp,%rax)
	sete	%dl
	movb	%dl, 5152(%rsp,%rax)
	movzbl	%dl, %edx
	addl	%edx, %ecx
	jmp	.L351
.L403:
	vcmplesd	%xmm0, %xmm3, %xmm1
	addq	$4, %rdx
	vblendvpd	%xmm1, %xmm0, %xmm3, %xmm0
	cmpq	%rdx, %r8
	jne	.L408
	jmp	.L407
.L435:
	movl	%ebx, %ecx
	xorl	%edx, %edx
	xorl	%eax, %eax
	jmp	.L340
.L572:
	movl	%r12d, %r14d
	movq	56(%rsp), %rbx
	movq	%r10, %r15
	movq	%r11, %r12
	testl	%ecx, %ecx
	je	.L414
	jmp	.L368
.L420:
	movslq	%ecx, %rax
	movq	%rdx, %r9
	subq	192(%rsp), %r9
	salq	$4, %rax
	addq	%r8, %rax
.L418:
	vmovsd	(%r9), %xmm1
	addq	$512, %r9
	addq	$16, %rax
	vmovsd	%xmm1, -16(%rax)
	vmovsd	-256(%r9), %xmm1
	vmovsd	%xmm1, -8(%rax)
	cmpq	%rdx, %r9
	jne	.L418
	jmp	.L419
.L441:
	xorl	%eax, %eax
	jmp	.L415
.L432:
	movl	136(%rsp), %esi
	movl	$1, 224(%rsp)
	testl	%esi, %esi
	jg	.L598
.L434:
	movq	240(%rsp), %rdx
	xorl	%eax, %eax
.L337:
	leaq	1(%rax), %rcx
	cmpq	%rdx, %rcx
	je	.L339
	addq	$2, %rax
	cmpq	%rdx, %rax
	jne	.L337
	jmp	.L339
.L398:
	leaq	1(%r9), %rax
	cmpq	%rax, %rsi
	je	.L400
.L599:
	addq	$2, %r9
	cmpq	%rsi, %r9
	je	.L414
	cmpb	$0, (%rdi,%r9)
	je	.L397
	leaq	1(%r9), %rax
	cmpq	%rax, %rsi
	jne	.L599
.L400:
	addl	$1, 224(%rsp)
	movl	224(%rsp), %eax
	cmpl	%eax, 180(%rsp)
	jge	.L334
	jmp	.L333
	.p2align 4,,10
	.p2align 3
.L587:
	movl	%r14d, %ecx
	xorl	%eax, %eax
	andl	$-8, %ecx
.L317:
	movq	184(%rsp), %rbx
	movl	%eax, %edx
	addl	$8, %eax
	movq	$0, (%rbx,%rdx)
	cmpl	%ecx, %eax
	jb	.L317
	addq	%rbx, %rax
	jmp	.L316
.L437:
	vpxor	%xmm3, %xmm3, %xmm3
	xorl	%esi, %esi
	xorl	%eax, %eax
	xorl	%ecx, %ecx
	jmp	.L363
.L436:
	xorl	%edx, %edx
	xorl	%eax, %eax
	vpxor	%xmm3, %xmm3, %xmm3
	xorl	%esi, %esi
	jmp	.L356
.L589:
	testl	%eax, %eax
	je	.L369
	movl	$0, 224(%rsp)
	jmp	.L368
.L429:
	movl	$1, %eax
	jmp	.L313
.L588:
	movq	%rax, %rdx
	movq	%rcx, %rax
	leaq	1(%rax), %rcx
	cmpq	%rdx, %rcx
	je	.L323
.L600:
	addq	$2, %rax
	cmpq	%rdx, %rax
	je	.L325
	leaq	1(%rax), %rcx
	cmpq	%rdx, %rcx
	jne	.L600
.L323:
	movl	96(%rsp), %ecx
	cmpl	%ecx, 180(%rsp)
	jge	.L331
	jmp	.L333
.L594:
	call	__stack_chk_fail@PLT
	.cfi_endproc
.LFE36:
	.size	ng_follow, .-ng_follow
	.p2align 4
	.globl	ng_track
	.type	ng_track, @function
ng_track:
.LFB37:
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
	subq	$4096, %rsp
	orq	$0, (%rsp)
	subq	$1056, %rsp
	.cfi_offset 15, -24
	.cfi_offset 14, -32
	.cfi_offset 13, -40
	.cfi_offset 12, -48
	.cfi_offset 3, -56
	movq	24(%rbp), %rax
	movq	%rax, 144(%rsp)
	movq	32(%rbp), %rax
	movq	%rdi, %rbx
	movl	%ecx, %r13d
	movq	%rdi, 200(%rsp)
	movl	%esi, 188(%rsp)
	movq	%rdx, 56(%rsp)
	movl	%ecx, 172(%rsp)
	movq	%r8, 48(%rsp)
	movl	%r9d, 120(%rsp)
	movq	%rax, 136(%rsp)
	movq	%fs:40, %rax
	movq	%rax, 5144(%rsp)
	xorl	%eax, %eax
	call	mk
	testq	%rax, %rax
	je	.L677
	movq	%rax, %r15
	movl	12(%rbx), %eax
	movl	8(%rbx), %r14d
	movl	%eax, 124(%rsp)
	testl	%r13d, %r13d
	js	.L606
	movslq	172(%rsp), %rax
	movq	136(%rsp), %rdi
	xorl	%esi, %esi
	leaq	8(,%rax,8), %rdx
	call	memset@PLT
.L606:
	movl	188(%rsp), %ebx
	testl	%ebx, %ebx
	jle	.L605
	movslq	188(%rsp), %r12
	movslq	%r14d, %rbx
	movl	%r14d, 248(%rsp)
	movq	%r15, %r13
	movq	%rbx, 104(%rsp)
	leal	-1(%r12), %eax
	movq	%r12, %rdi
	shrl	$5, %eax
	salq	$4, %rdi
	addl	$1, %eax
	movq	%rdi, 160(%rsp)
	salq	$5, %rax
	movq	%rax, %r8
	movq	%rbx, %rax
	salq	$6, %rax
	movq	%rax, 152(%rsp)
	movslq	124(%rsp), %rax
	imulq	%rax, %rdi
	movq	%rdi, 64(%rsp)
	movq	%rbx, %rdi
	salq	$9, %rbx
	addq	%rdi, %rax
	movq	%rbx, 192(%rsp)
	addq	%r15, %rbx
	leaq	0(,%rdi,8), %r14
	salq	$9, %rax
	movq	%rbx, 88(%rsp)
	movq	%r12, %rbx
	xorl	%r12d, %r12d
	addq	%r15, %rax
	movq	%rax, 128(%rsp)
	leaq	0(,%rdi,4), %rax
	movq	%rax, 264(%rsp)
.L673:
	movl	188(%rsp), %edi
	movl	$32, %eax
	movl	248(%rsp), %r11d
	subl	%r12d, %edi
	cmpl	%eax, %edi
	cmovle	%edi, %eax
	movl	%eax, 252(%rsp)
	testl	%r11d, %r11d
	jle	.L607
.L672:
	movslq	252(%rsp), %r15
	movq	56(%rsp), %rax
	xorl	%r9d, %r9d
	movq	%r15, %rsi
	leaq	8(%rax), %rdx
	leaq	0(,%r15,8), %rdi
	leal	-1(%r15), %eax
	shrl	$2, %esi
	leaq	256(%r13,%rdi), %r11
	movl	%eax, 184(%rsp)
	movl	%esi, %r10d
	movq	%r13, %rax
.L608:
	cmpl	$1, 252(%rsp)
	je	.L618
	movq	%r14, 256(%rsp)
.L617:
	leaq	-8(%rdx), %rcx
	cmpq	%r11, %rcx
	setnb	%sil
	cmpq	%rdx, %rax
	setnb	%cl
	orb	%sil, %cl
	je	.L829
	leaq	8(%rdx), %rcx
	cmpq	%rcx, %rax
	setnb	%sil
	cmpq	%r11, %rdx
	setnb	%cl
	orb	%sil, %cl
	je	.L829
	cmpl	$2, 184(%rsp)
	jbe	.L678
	vbroadcastsd	-8(%rdx), %ymm1
	vbroadcastsd	(%rdx), %ymm0
	vmovupd	%ymm1, (%rax)
	vmovupd	%ymm0, 256(%rax)
	cmpl	$1, %r10d
	je	.L615
	vmovupd	%ymm1, 32(%rax)
	vmovupd	%ymm0, 288(%rax)
	cmpl	$2, %r10d
	je	.L615
	vmovupd	%ymm1, 64(%rax)
	vmovupd	%ymm0, 320(%rax)
	cmpl	$3, %r10d
	je	.L615
	vmovupd	%ymm1, 96(%rax)
	vmovupd	%ymm0, 352(%rax)
	cmpl	$4, %r10d
	je	.L615
	vmovupd	%ymm1, 128(%rax)
	vmovupd	%ymm0, 384(%rax)
	cmpl	$5, %r10d
	je	.L615
	vmovupd	%ymm1, 160(%rax)
	vmovupd	%ymm0, 416(%rax)
	cmpl	$6, %r10d
	je	.L615
	vmovupd	%ymm1, 192(%rax)
	vmovupd	%ymm0, 448(%rax)
	cmpl	$8, %r10d
	jne	.L615
	vmovupd	%ymm1, 224(%rax)
	vmovupd	%ymm0, 480(%rax)
.L609:
	addq	$64, %r9
	cmpq	152(%rsp), %r9
	je	.L827
.L842:
	addq	$512, %rax
	addq	$16, %rdx
	addq	$512, %r11
	jmp	.L617
.L615:
	movl	252(%rsp), %r14d
	movl	%r14d, %ecx
	andl	$-4, %ecx
	movl	%ecx, %esi
	cmpl	%r14d, %ecx
	je	.L609
	subl	%ecx, %r14d
	cmpl	$1, %r14d
	je	.L610
.L614:
	vmovsd	(%rdx), %xmm0
	vmovddup	-8(%rdx), %xmm1
	addq	%r9, %rsi
	vmovddup	%xmm0, %xmm0
	vmovupd	%xmm1, 0(%r13,%rsi,8)
	vmovupd	%xmm0, 256(%r13,%rsi,8)
	testb	$1, %r14b
	je	.L609
	andl	$-2, %r14d
	addl	%r14d, %ecx
.L610:
	vmovsd	-8(%rdx), %xmm0
	movslq	%ecx, %rcx
	addq	$64, %r9
	vmovsd	%xmm0, (%rax,%rcx,8)
	vmovsd	(%rdx), %xmm0
	vmovsd	%xmm0, 256(%rax,%rcx,8)
	cmpq	152(%rsp), %r9
	jne	.L842
.L827:
	movq	256(%rsp), %r14
.L616:
	movl	172(%rsp), %r9d
	testl	%r9d, %r9d
	js	.L624
	movq	%r12, %rsi
	movq	104(%rsp), %r12
	movq	%r15, %rdx
	movq	%r8, %r15
.L671:
	movq	48(%rsp), %rdi
	movq	%rsi, %rax
	movq	%rbx, 40(%rsp)
	movq	%rdx, %r8
	salq	$4, %rax
	movq	%r15, 32(%rsp)
	movq	$0, 176(%rsp)
	leaq	(%rdi,%rax), %r10
	movq	%rdx, %rax
	movq	%rsi, %rdi
	salq	$4, %rax
	movq	%r10, 96(%rsp)
	movq	%rax, 80(%rsp)
	leaq	0(,%rdx,8), %rax
	movq	%rax, 112(%rsp)
	leaq	528(%rsp,%rax), %rax
	movq	%rax, 72(%rsp)
.L622:
	movl	16(%rbp), %esi
	movl	176(%rsp), %ebx
	cmpl	%ebx, 172(%rsp)
	jle	.L626
	movl	124(%rsp), %ecx
	movq	88(%rsp), %rdx
	movq	96(%rsp), %rax
	testl	%ecx, %ecx
	jle	.L636
	movl	252(%rsp), %r10d
	andl	$-4, %r10d
	leal	(%r10,%r10), %ecx
	movslq	%ecx, %r9
	leal	3(%rcx), %esi
	addl	$5, %ecx
	leaq	1(%r9), %r15
	movslq	%esi, %rbx
	movslq	%ecx, %r11
.L627:
	cmpl	$2, 184(%rsp)
	jbe	.L630
	movq	112(%rsp), %rsi
	movl	%r10d, %ecx
	movq	%rdi, 256(%rsp)
	addq	$256, %rsi
	movq	%rsi, 240(%rsp)
	leaq	0(,%rcx,8), %rsi
	movq	%rsi, 232(%rsp)
.L637:
	movq	240(%rsp), %rdi
	leaq	(%rdi,%rdx), %rcx
	cmpq	%rcx, %rax
	jnb	.L684
	movq	80(%rsp), %rdi
	leaq	(%rdi,%rax), %rcx
	cmpq	%rcx, %rdx
	jb	.L832
.L684:
	vmovupd	(%rax), %ymm0
	vunpcklpd	32(%rax), %ymm0, %ymm0
	movl	252(%rsp), %ecx
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, (%rdx)
	vmovupd	(%rax), %ymm0
	vunpckhpd	32(%rax), %ymm0, %ymm0
	shrl	$2, %ecx
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 256(%rdx)
	cmpl	$1, %ecx
	je	.L632
	vmovupd	64(%rax), %ymm0
	vunpcklpd	96(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 32(%rdx)
	vmovupd	64(%rax), %ymm0
	vunpckhpd	96(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 288(%rdx)
	cmpl	$2, %ecx
	je	.L632
	vmovupd	128(%rax), %ymm0
	vunpcklpd	160(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 64(%rdx)
	vmovupd	128(%rax), %ymm0
	vunpckhpd	160(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 320(%rdx)
	cmpl	$3, %ecx
	je	.L632
	vmovupd	192(%rax), %ymm0
	vunpcklpd	224(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 96(%rdx)
	vmovupd	192(%rax), %ymm0
	vunpckhpd	224(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 352(%rdx)
	cmpl	$4, %ecx
	je	.L632
	vmovupd	256(%rax), %ymm0
	vunpcklpd	288(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 128(%rdx)
	vmovupd	256(%rax), %ymm0
	vunpckhpd	288(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 384(%rdx)
	cmpl	$5, %ecx
	je	.L632
	vmovupd	320(%rax), %ymm0
	vunpcklpd	352(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 160(%rdx)
	vmovupd	320(%rax), %ymm0
	vunpckhpd	352(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 416(%rdx)
	cmpl	$6, %ecx
	je	.L632
	vmovupd	384(%rax), %ymm0
	vunpcklpd	416(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 192(%rdx)
	vmovupd	384(%rax), %ymm0
	vunpckhpd	416(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 448(%rdx)
	cmpl	$8, %ecx
	jne	.L632
	vmovupd	448(%rax), %ymm0
	vunpcklpd	480(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 224(%rdx)
	vmovupd	448(%rax), %ymm0
	vunpckhpd	480(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 480(%rdx)
.L633:
	addq	$512, %rdx
	cmpq	%rdx, 128(%rsp)
	je	.L833
	addq	160(%rsp), %rax
	jmp	.L637
.L678:
	movl	252(%rsp), %r14d
	xorl	%esi, %esi
	xorl	%ecx, %ecx
	jmp	.L614
.L829:
	movq	256(%rsp), %r14
.L618:
	leaq	(%rax,%rdi), %rsi
	movq	%rax, %rcx
.L612:
	vmovsd	-8(%rdx), %xmm0
	addq	$8, %rcx
	vmovsd	%xmm0, -8(%rcx)
	vmovsd	(%rdx), %xmm0
	vmovsd	%xmm0, 248(%rcx)
	cmpq	%rsi, %rcx
	jne	.L612
	addq	$512, %rax
	addq	$16, %rdx
	addq	$512, %r11
	addq	$64, %r9
	cmpq	152(%rsp), %r9
	jne	.L608
	jmp	.L616
.L666:
	movq	256(%rsp), %r8
	addq	$32, %r12
	cmpq	%r8, %r12
	jne	.L673
.L838:
	movq	%r13, %r15
	vzeroupper
.L605:
	movq	%r15, %rdi
	call	free@PLT
	xorl	%eax, %eax
.L601:
	movq	5144(%rsp), %rdx
	subq	%fs:40, %rdx
	jne	.L843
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
.L632:
	.cfi_restore_state
	movl	252(%rsp), %edi
	cmpl	%r10d, %edi
	je	.L633
	vmovsd	(%rax,%r9,8), %xmm0
	movq	232(%rsp), %rcx
	leal	1(%r10), %esi
	vmovsd	%xmm0, (%rdx,%rcx)
	vmovsd	(%rax,%r15,8), %xmm0
	vmovsd	%xmm0, 256(%rdx,%rcx)
	cmpl	%edi, %esi
	jge	.L633
	vmovsd	16(%rax,%r9,8), %xmm0
	leal	2(%r10), %esi
	vmovsd	%xmm0, 8(%rdx,%rcx)
	vmovsd	(%rax,%rbx,8), %xmm0
	vmovsd	%xmm0, 264(%rdx,%rcx)
	cmpl	%edi, %esi
	jge	.L633
	vmovsd	32(%rax,%r9,8), %xmm0
	vmovsd	%xmm0, 16(%rdx,%rcx)
	vmovsd	(%rax,%r11,8), %xmm0
	vmovsd	%xmm0, 272(%rdx,%rcx)
	jmp	.L633
.L833:
	movq	256(%rsp), %rdi
.L636:
	movl	120(%rsp), %esi
.L626:
	testl	%esi, %esi
	jle	.L655
	leaq	1040(%rsp), %rax
	movl	%esi, 28(%rsp)
	leaq	272(%rsp), %r15
	movq	%rax, 216(%rsp)
	leaq	3088(%rsp), %rax
	leaq	400(%rsp), %rbx
	movl	$0, 168(%rsp)
	movq	%rax, 208(%rsp)
	movq	%rdi, 16(%rsp)
	movq	%r8, 8(%rsp)
	vzeroupper
.L628:
	movl	252(%rsp), %edx
	movq	200(%rsp), %rdi
	movq	%r13, %rsi
	call	run
	leaq	784(%rsp), %rax
	movq	%r13, 224(%rsp)
	movq	%rax, 240(%rsp)
	leaq	528(%rsp), %rax
	movq	%rax, 232(%rsp)
	movl	$0, 256(%rsp)
	.p2align 4
	.p2align 3
.L638:
	movl	248(%rsp), %eax
	testl	%eax, %eax
	jle	.L844
.L647:
	movq	200(%rsp), %rax
	movslq	256(%rsp), %r8
	xorl	%edi, %edi
	movq	216(%rsp), %rsi
	movq	208(%rsp), %rcx
	movq	72(%rax), %r11
	movq	80(%rax), %r10
	leaq	32(%r8), %r9
	.p2align 4
	.p2align 3
.L644:
	movslq	(%r11,%rdi,4), %rax
	testl	%eax, %eax
	js	.L682
	salq	$9, %rax
	addq	%r13, %rax
	vmovsd	(%rax,%r8,8), %xmm1
	vmovsd	(%rax,%r9,8), %xmm0
	vxorpd	.LC3(%rip), %xmm1, %xmm1
	vxorpd	.LC3(%rip), %xmm0, %xmm0
.L639:
	vmovsd	%xmm1, (%r15,%rdi,8)
	xorl	%eax, %eax
	vmovsd	%xmm0, (%rbx,%rdi,8)
	.p2align 6
	.p2align 4
	.p2align 3
.L643:
	movslq	(%r10,%rax,4), %rdx
	testl	%edx, %edx
	js	.L640
	salq	$9, %rdx
	addq	%r13, %rdx
	vmovsd	(%rdx,%r9,8), %xmm0
	vmovsd	(%rdx,%r8,8), %xmm1
	vmovsd	%xmm0, (%rcx,%rax,8)
	vmovsd	%xmm1, (%rsi,%rax,8)
	addq	$1, %rax
	cmpq	%r12, %rax
	jne	.L643
.L642:
	addq	$1, %rdi
	addq	%r14, %rsi
	addq	%r14, %rcx
	addq	264(%rsp), %r10
	cmpq	%r12, %rdi
	jne	.L644
	movq	208(%rsp), %rdx
	movl	248(%rsp), %edi
	movq	%rbx, %r8
	movq	%r15, %rcx
	movq	216(%rsp), %rsi
	call	csolve
	vmovsd	.LC11(%rip), %xmm4
	testl	%eax, %eax
	jne	.L845
	movq	192(%rsp), %rdi
	vxorpd	%xmm6, %xmm6, %xmm6
	movq	%r15, %rcx
	movq	%rbx, %rdx
	movq	224(%rsp), %rax
	vmovapd	%xmm6, %xmm5
	leaq	(%rdi,%rax), %rsi
	.p2align 4
	.p2align 3
.L653:
	vmovsd	(%rdx), %xmm3
	vmovsd	(%rcx), %xmm1
	addq	$8, %rdx
	addq	$8, %rcx
	vaddsd	256(%rax), %xmm3, %xmm2
	vaddsd	(%rax), %xmm1, %xmm0
	addq	$512, %rax
	vmulsd	%xmm3, %xmm3, %xmm3
	vmovsd	%xmm2, -256(%rax)
	vmulsd	%xmm2, %xmm2, %xmm2
	vmovsd	%xmm0, -512(%rax)
	vfmadd132sd	%xmm1, %xmm3, %xmm1
	vfmadd132sd	%xmm0, %xmm2, %xmm0
	vsqrtsd	%xmm1, %xmm1, %xmm1
	vsqrtsd	%xmm0, %xmm0, %xmm0
	vcmpnlesd	%xmm5, %xmm1, %xmm2
	vblendvpd	%xmm2, %xmm1, %xmm5, %xmm2
	vcmpnlesd	%xmm6, %xmm0, %xmm1
	vmovapd	%xmm2, %xmm5
	vblendvpd	%xmm1, %xmm0, %xmm6, %xmm1
	vmovapd	%xmm1, %xmm6
	cmpq	%rax, %rsi
	jne	.L653
.L675:
	movq	232(%rsp), %rax
	movq	240(%rsp), %rdi
	addl	$1, 256(%rsp)
	movl	256(%rsp), %esi
	vmovsd	%xmm5, (%rax)
	addq	$8, %rdi
	addq	$8, %rax
	vmovsd	%xmm6, -8(%rdi)
	addq	$8, 224(%rsp)
	movq	%rax, 232(%rsp)
	movq	%rdi, 240(%rsp)
	cmpl	252(%rsp), %esi
	jne	.L638
.L648:
	addl	$1, 168(%rsp)
	movl	28(%rsp), %edi
	cmpl	%edi, 168(%rsp)
	jne	.L628
	movq	16(%rsp), %rdi
	movq	8(%rsp), %r8
.L655:
	movq	136(%rsp), %rax
	movq	176(%rsp), %rbx
	vmovsd	(%rax,%rbx,8), %xmm1
	leaq	528(%rsp), %rax
.L629:
	vmovsd	(%rax), %xmm0
	vcomisd	%xmm0, %xmm1
	jnb	.L656
	movq	136(%rsp), %rbx
	movq	176(%rsp), %rsi
	vmovapd	%xmm0, %xmm1
	vmovsd	%xmm0, (%rbx,%rsi,8)
.L656:
	addq	$8, %rax
	cmpq	%rax, 72(%rsp)
	jne	.L629
	addq	$1, 176(%rsp)
	movq	64(%rsp), %rcx
	movq	176(%rsp), %rax
	addq	%rcx, 96(%rsp)
	cmpl	%eax, 172(%rsp)
	jge	.L622
	movq	%rdi, %rsi
	movq	40(%rsp), %rbx
	movq	32(%rsp), %r15
	movq	%r8, %rdx
	movl	248(%rsp), %edi
	testl	%edi, %edi
	jle	.L846
	movq	%r15, %r8
	movq	%rsi, %r12
	movq	%rdx, %r15
.L624:
	movq	%r15, %rax
	salq	$3, %r15
	movq	%r12, %rdx
	movq	%r12, %r11
	leaq	256(%r15), %rdi
	salq	$4, %rax
	salq	$4, %rdx
	xorl	%r9d, %r9d
	movl	252(%rsp), %r10d
	movq	%rdi, 232(%rsp)
	movq	%rax, 240(%rsp)
	addq	144(%rsp), %rdx
	movq	%r13, %rax
	shrl	$2, %r10d
.L658:
	cmpl	$1, 252(%rsp)
	je	.L669
	movq	%r15, 224(%rsp)
	movq	%r8, 256(%rsp)
.L667:
	movq	232(%rsp), %rdi
	leaq	(%rdi,%rax), %rcx
	cmpq	%rcx, %rdx
	jnb	.L670
	movq	240(%rsp), %rdi
	leaq	(%rdi,%rdx), %rcx
	cmpq	%rcx, %rax
	jb	.L847
.L670:
	cmpl	$2, 184(%rsp)
	jbe	.L683
	vmovupd	(%rax), %ymm0
	vmovupd	256(%rax), %ymm1
	vpermpd	$68, %ymm0, %ymm2
	vpermpd	$68, %ymm1, %ymm3
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm1, %ymm1
	vshufpd	$12, %ymm3, %ymm2, %ymm2
	vmovupd	%ymm2, (%rdx)
	vshufpd	$12, %ymm1, %ymm0, %ymm0
	vmovupd	%ymm0, 32(%rdx)
	cmpl	$1, %r10d
	je	.L665
	vmovupd	32(%rax), %ymm0
	vmovupd	288(%rax), %ymm1
	vpermpd	$68, %ymm0, %ymm2
	vpermpd	$68, %ymm1, %ymm3
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm1, %ymm1
	vshufpd	$12, %ymm3, %ymm2, %ymm2
	vmovupd	%ymm2, 64(%rdx)
	vshufpd	$12, %ymm1, %ymm0, %ymm0
	vmovupd	%ymm0, 96(%rdx)
	cmpl	$2, %r10d
	je	.L665
	vmovupd	64(%rax), %ymm0
	vmovupd	320(%rax), %ymm1
	vpermpd	$68, %ymm0, %ymm2
	vpermpd	$68, %ymm1, %ymm3
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm1, %ymm1
	vshufpd	$12, %ymm3, %ymm2, %ymm2
	vmovupd	%ymm2, 128(%rdx)
	vshufpd	$12, %ymm1, %ymm0, %ymm0
	vmovupd	%ymm0, 160(%rdx)
	cmpl	$3, %r10d
	je	.L665
	vmovupd	96(%rax), %ymm0
	vmovupd	352(%rax), %ymm1
	vpermpd	$68, %ymm0, %ymm2
	vpermpd	$68, %ymm1, %ymm3
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm1, %ymm1
	vshufpd	$12, %ymm3, %ymm2, %ymm2
	vmovupd	%ymm2, 192(%rdx)
	vshufpd	$12, %ymm1, %ymm0, %ymm0
	vmovupd	%ymm0, 224(%rdx)
	cmpl	$4, %r10d
	je	.L665
	vmovupd	128(%rax), %ymm0
	vmovupd	384(%rax), %ymm1
	vpermpd	$68, %ymm0, %ymm2
	vpermpd	$68, %ymm1, %ymm3
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm1, %ymm1
	vshufpd	$12, %ymm3, %ymm2, %ymm2
	vmovupd	%ymm2, 256(%rdx)
	vshufpd	$12, %ymm1, %ymm0, %ymm0
	vmovupd	%ymm0, 288(%rdx)
	cmpl	$5, %r10d
	je	.L665
	vmovupd	160(%rax), %ymm0
	vmovupd	416(%rax), %ymm1
	vpermpd	$68, %ymm0, %ymm2
	vpermpd	$68, %ymm1, %ymm3
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm1, %ymm1
	vshufpd	$12, %ymm3, %ymm2, %ymm2
	vmovupd	%ymm2, 320(%rdx)
	vshufpd	$12, %ymm1, %ymm0, %ymm0
	vmovupd	%ymm0, 352(%rdx)
	cmpl	$6, %r10d
	je	.L665
	vmovupd	192(%rax), %ymm0
	vmovupd	448(%rax), %ymm1
	vpermpd	$68, %ymm0, %ymm2
	vpermpd	$68, %ymm1, %ymm3
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm1, %ymm1
	vshufpd	$12, %ymm3, %ymm2, %ymm2
	vmovupd	%ymm2, 384(%rdx)
	vshufpd	$12, %ymm1, %ymm0, %ymm0
	vmovupd	%ymm0, 416(%rdx)
	cmpl	$8, %r10d
	jne	.L665
	vmovupd	224(%rax), %ymm0
	vmovupd	480(%rax), %ymm1
	vpermpd	$68, %ymm0, %ymm2
	vpermpd	$68, %ymm1, %ymm3
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm1, %ymm1
	vshufpd	$12, %ymm3, %ymm2, %ymm2
	vmovupd	%ymm2, 448(%rdx)
	vshufpd	$12, %ymm1, %ymm0, %ymm0
	vmovupd	%ymm0, 480(%rdx)
.L659:
	addq	$64, %r9
	cmpq	152(%rsp), %r9
	je	.L666
	addq	$512, %rax
	addq	160(%rsp), %rdx
	addq	%rbx, %r11
	jmp	.L667
	.p2align 4,,10
	.p2align 3
.L640:
	movq	$0x000000000, (%rsi,%rax,8)
	movq	$0x000000000, (%rcx,%rax,8)
	addq	$1, %rax
	cmpq	%r12, %rax
	jne	.L643
	jmp	.L642
	.p2align 4,,10
	.p2align 3
.L682:
	vxorpd	%xmm1, %xmm1, %xmm1
	vmovapd	%xmm1, %xmm0
	jmp	.L639
.L845:
	movq	232(%rsp), %rax
	movl	248(%rsp), %edi
	vmovsd	%xmm4, (%rax)
	movq	240(%rsp), %rax
	vmovsd	%xmm4, (%rax)
	movq	224(%rsp), %rax
	vmovsd	%xmm4, 256(%rax)
	vmovsd	%xmm4, (%rax)
	cmpl	$1, %edi
	je	.L646
	vmovsd	%xmm4, 768(%rax)
	vmovsd	%xmm4, 512(%rax)
	cmpl	$2, %edi
	je	.L646
	vmovsd	%xmm4, 1280(%rax)
	vmovsd	%xmm4, 1024(%rax)
	cmpl	$3, %edi
	je	.L646
	vmovsd	%xmm4, 1792(%rax)
	vmovsd	%xmm4, 1536(%rax)
	cmpl	$4, %edi
	je	.L646
	vmovsd	%xmm4, 2304(%rax)
	vmovsd	%xmm4, 2048(%rax)
	cmpl	$5, %edi
	je	.L646
	vmovsd	%xmm4, 2816(%rax)
	vmovsd	%xmm4, 2560(%rax)
	cmpl	$6, %edi
	je	.L646
	vmovsd	%xmm4, 3328(%rax)
	vmovsd	%xmm4, 3072(%rax)
	cmpl	$7, %edi
	je	.L646
	vmovsd	%xmm4, 3840(%rax)
	vmovsd	%xmm4, 3584(%rax)
	cmpl	$8, %edi
	je	.L646
	vmovsd	%xmm4, 4352(%rax)
	vmovsd	%xmm4, 4096(%rax)
	cmpl	$9, %edi
	je	.L646
	vmovsd	%xmm4, 4864(%rax)
	vmovsd	%xmm4, 4608(%rax)
	cmpl	$10, %edi
	je	.L646
	vmovsd	%xmm4, 5376(%rax)
	vmovsd	%xmm4, 5120(%rax)
	cmpl	$11, %edi
	je	.L646
	vmovsd	%xmm4, 5888(%rax)
	vmovsd	%xmm4, 5632(%rax)
	cmpl	$12, %edi
	je	.L646
	vmovsd	%xmm4, 6400(%rax)
	vmovsd	%xmm4, 6144(%rax)
	cmpl	$13, %edi
	je	.L646
	vmovsd	%xmm4, 6912(%rax)
	vmovsd	%xmm4, 6656(%rax)
	cmpl	$14, %edi
	je	.L646
	vmovsd	%xmm4, 7424(%rax)
	vmovsd	%xmm4, 7168(%rax)
	cmpl	$16, %edi
	jne	.L646
	vmovsd	%xmm4, 7936(%rax)
	vmovsd	%xmm4, 7680(%rax)
.L646:
	addl	$1, 256(%rsp)
	movl	256(%rsp), %eax
	addq	$8, 232(%rsp)
	addq	$8, 240(%rsp)
	addq	$8, 224(%rsp)
	cmpl	%eax, 252(%rsp)
	jne	.L647
	jmp	.L648
.L844:
	movq	%r13, %rax
	movq	%r12, %r13
	movq	%rax, %r12
.L654:
	movq	208(%rsp), %rdx
	movl	248(%rsp), %edi
	movq	%rbx, %r8
	movq	%r15, %rcx
	movq	216(%rsp), %rsi
	call	csolve
	testl	%eax, %eax
	jne	.L674
	movq	%r12, %rax
	vxorpd	%xmm6, %xmm6, %xmm6
	movq	%r13, %r12
	vmovapd	%xmm6, %xmm5
	movq	%rax, %r13
	jmp	.L675
.L674:
	movq	232(%rsp), %rax
	movq	240(%rsp), %rdi
	vmovsd	.LC11(%rip), %xmm0
	addl	$1, 256(%rsp)
	addq	$8, %rax
	addq	$8, %rdi
	addq	$8, 224(%rsp)
	movl	256(%rsp), %esi
	vmovsd	%xmm0, -8(%rax)
	vmovsd	%xmm0, -8(%rdi)
	movq	%rax, 232(%rsp)
	movq	%rdi, 240(%rsp)
	cmpl	252(%rsp), %esi
	jne	.L654
	movq	%r12, %rax
	movq	%r13, %r12
	movq	%rax, %r13
	jmp	.L648
.L832:
	movq	256(%rsp), %rdi
.L630:
	xorl	%ecx, %ecx
.L634:
	vmovsd	(%rax,%rcx,2), %xmm0
	vmovsd	%xmm0, (%rdx,%rcx)
	vmovsd	8(%rax,%rcx,2), %xmm0
	vmovsd	%xmm0, 256(%rdx,%rcx)
	addq	$8, %rcx
	cmpq	%rcx, 112(%rsp)
	jne	.L634
	addq	160(%rsp), %rax
	addq	$512, %rdx
	cmpq	%rdx, 128(%rsp)
	jne	.L627
	movl	120(%rsp), %esi
	jmp	.L626
.L665:
	movl	252(%rsp), %edi
	movl	%edi, %esi
	andl	$-4, %esi
	movl	%esi, %ecx
	cmpl	%edi, %esi
	je	.L659
	subl	%esi, %edi
	cmpl	$1, %edi
	je	.L660
.L664:
	leaq	(%rcx,%r9), %r15
	addq	%r11, %rcx
	vmovupd	0(%r13,%r15,8), %xmm0
	salq	$4, %rcx
	addq	144(%rsp), %rcx
	vmovupd	256(%r13,%r15,8), %xmm1
	vunpcklpd	%xmm1, %xmm0, %xmm2
	vunpckhpd	%xmm1, %xmm0, %xmm0
	vmovupd	%xmm2, (%rcx)
	vmovupd	%xmm0, 16(%rcx)
	testb	$1, %dil
	je	.L659
	andl	$-2, %edi
	addl	%edi, %esi
.L660:
	movslq	%esi, %rsi
	movq	144(%rsp), %rdi
	vmovsd	(%rax,%rsi,8), %xmm0
	leaq	(%rsi,%r11), %rcx
	salq	$4, %rcx
	vmovsd	%xmm0, (%rdi,%rcx)
	vmovsd	256(%rax,%rsi,8), %xmm0
	vmovsd	%xmm0, 8(%rdi,%rcx)
	jmp	.L659
.L683:
	movl	252(%rsp), %edi
	xorl	%esi, %esi
	xorl	%ecx, %ecx
	jmp	.L664
.L846:
	addq	$32, %rsi
	cmpq	%r15, %rsi
	je	.L838
	movl	188(%rsp), %edi
	movl	$32, %eax
	subl	%esi, %edi
	cmpl	%eax, %edi
	cmovle	%edi, %eax
	movl	%eax, 252(%rsp)
	movslq	%eax, %rdx
	subl	$1, %eax
	movl	%eax, 184(%rsp)
	jmp	.L671
.L847:
	movq	224(%rsp), %r15
	movq	256(%rsp), %r8
.L669:
	leaq	(%r15,%rax), %rdi
	movq	%rdx, %rsi
	movq	%rax, %rcx
.L662:
	vmovsd	(%rcx), %xmm0
	addq	$8, %rcx
	addq	$16, %rsi
	vmovsd	%xmm0, -16(%rsi)
	vmovsd	248(%rcx), %xmm0
	vmovsd	%xmm0, -8(%rsi)
	cmpq	%rcx, %rdi
	jne	.L662
	addq	$512, %rax
	addq	160(%rsp), %rdx
	addq	%rbx, %r11
	addq	$64, %r9
	cmpq	152(%rsp), %r9
	jne	.L658
	addq	$32, %r12
	cmpq	%r8, %r12
	je	.L838
	movl	188(%rsp), %edi
	movl	$32, %eax
	subl	%r12d, %edi
	cmpl	%eax, %edi
	cmovle	%edi, %eax
	movl	%eax, 252(%rsp)
	jmp	.L672
.L677:
	movl	$1, %eax
	jmp	.L601
.L607:
	movl	172(%rsp), %r10d
	testl	%r10d, %r10d
	jns	.L848
.L621:
	addq	$32, %r12
	cmpq	%r8, %r12
	je	.L838
	movl	188(%rsp), %eax
	movl	$32, %edx
	movl	172(%rsp), %r10d
	subl	%r12d, %eax
	cmpl	%edx, %eax
	cmovg	%edx, %eax
	testl	%r10d, %r10d
	js	.L621
.L848:
	movl	%eax, 252(%rsp)
	movslq	%eax, %rdx
	subl	$1, %eax
	movq	%r12, %rsi
	movl	%eax, 184(%rsp)
	movq	104(%rsp), %r12
	movq	%r8, %r15
	jmp	.L671
.L843:
	call	__stack_chk_fail@PLT
	.cfi_endproc
.LFE37:
	.size	ng_track, .-ng_track
	.p2align 4
	.globl	ng_values
	.type	ng_values, @function
ng_values:
.LFB38:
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
	movq	%rdx, %r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	.cfi_offset 13, -40
	.cfi_offset 12, -48
	.cfi_offset 3, -56
	movl	%esi, %ebx
	andq	$-32, %rsp
	subq	$160, %rsp
	movq	%rdi, 48(%rsp)
	movl	%esi, 144(%rsp)
	movl	%ecx, 44(%rsp)
	movq	%r8, 32(%rsp)
	movq	%r9, 16(%rsp)
	call	mk
	testq	%rax, %rax
	je	.L879
	movq	%rax, %r12
	testl	%ebx, %ebx
	jle	.L878
	movq	48(%rsp), %rax
	movslq	144(%rsp), %r15
	xorl	%r8d, %r8d
	movl	4(%rax), %ebx
	leal	-1(%r15), %eax
	movq	%r15, %r13
	shrl	$5, %eax
	salq	$4, %r13
	addl	$1, %eax
	movl	%ebx, 40(%rsp)
	salq	$5, %rax
	movq	%r13, 152(%rsp)
	movq	%r14, %r13
	movq	%rax, 24(%rsp)
	movslq	%ebx, %rax
	movq	32(%rsp), %rbx
	salq	$9, %rax
	addq	%r12, %rax
	movq	%rax, 136(%rsp)
	movslq	44(%rsp), %rax
	leaq	(%rbx,%rax,4), %rax
	movq	%rax, 128(%rsp)
	.p2align 4
	.p2align 3
.L877:
	movl	144(%rsp), %eax
	movl	$32, %ebx
	movl	40(%rsp), %edx
	subl	%r8d, %eax
	cmpl	%ebx, %eax
	movl	%eax, 148(%rsp)
	cmovle	%eax, %ebx
	testl	%edx, %edx
	jle	.L852
	movl	%ebx, %r10d
	movslq	%ebx, %rdx
	movq	%r8, %rax
	movq	%r8, 56(%rsp)
	andl	$-4, %r10d
	leal	-1(%rbx), %esi
	salq	$4, %rax
	leal	1(%r10), %r14d
	movl	%r10d, %r11d
	movl	%esi, 80(%rsp)
	movq	%rdx, %rsi
	movslq	%r14d, %rcx
	leaq	0(,%r11,8), %rdi
	salq	$4, %rsi
	addq	%r13, %rax
	movq	%rcx, 104(%rsp)
	leal	2(%r10), %ecx
	movq	%rdi, 120(%rsp)
	movslq	%ecx, %rdi
	movq	%rsi, 112(%rsp)
	leaq	0(,%rdx,8), %rsi
	movq	%r12, %rdx
	movl	%ecx, 96(%rsp)
	movq	%rdi, 72(%rsp)
	movq	%rsi, 88(%rsp)
	movq	%r8, %rsi
	movq	%r12, %r8
	movq	152(%rsp), %r12
.L853:
	cmpl	$2, 80(%rsp)
	jbe	.L859
	movq	88(%rsp), %rcx
	movq	%r8, 64(%rsp)
	leaq	256(%rcx), %r9
	movl	%ebx, %ecx
	leaq	(%r9,%rdx), %rdi
	shrl	$2, %ecx
	cmpq	%rdi, %rax
	jnb	.L860
	movq	112(%rsp), %rdi
	addq	%rax, %rdi
	cmpq	%rdi, %rdx
	jb	.L977
	.p2align 4
	.p2align 3
.L860:
	vmovupd	(%rax), %ymm0
	vunpcklpd	32(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, (%rdx)
	vmovupd	(%rax), %ymm0
	vunpckhpd	32(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 256(%rdx)
	cmpl	$1, %ecx
	je	.L857
	vmovupd	64(%rax), %ymm0
	vunpcklpd	96(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 32(%rdx)
	vmovupd	64(%rax), %ymm0
	vunpckhpd	96(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 288(%rdx)
	cmpl	$2, %ecx
	je	.L857
	vmovupd	128(%rax), %ymm0
	vunpcklpd	160(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 64(%rdx)
	vmovupd	128(%rax), %ymm0
	vunpckhpd	160(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 320(%rdx)
	cmpl	$3, %ecx
	je	.L857
	vmovupd	192(%rax), %ymm0
	vunpcklpd	224(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 96(%rdx)
	vmovupd	192(%rax), %ymm0
	vunpckhpd	224(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 352(%rdx)
	cmpl	$4, %ecx
	je	.L857
	vmovupd	256(%rax), %ymm0
	vunpcklpd	288(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 128(%rdx)
	vmovupd	256(%rax), %ymm0
	vunpckhpd	288(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 384(%rdx)
	cmpl	$5, %ecx
	je	.L857
	vmovupd	320(%rax), %ymm0
	vunpcklpd	352(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 160(%rdx)
	vmovupd	320(%rax), %ymm0
	vunpckhpd	352(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 416(%rdx)
	cmpl	$6, %ecx
	je	.L857
	vmovupd	384(%rax), %ymm0
	vunpcklpd	416(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 192(%rdx)
	vmovupd	384(%rax), %ymm0
	vunpckhpd	416(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 448(%rdx)
	cmpl	$8, %ecx
	jne	.L857
	vmovupd	448(%rax), %ymm0
	vunpcklpd	480(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 224(%rdx)
	vmovupd	448(%rax), %ymm0
	vunpckhpd	480(%rax), %ymm0, %ymm0
	vpermpd	$216, %ymm0, %ymm0
	vmovupd	%ymm0, 480(%rdx)
.L854:
	addq	$512, %rdx
	cmpq	%rdx, 136(%rsp)
	je	.L973
	addq	%r12, %rax
	leaq	(%r9,%rdx), %rdi
	addq	%r15, %rsi
	cmpq	%rdi, %rax
	jnb	.L860
	movq	112(%rsp), %rdi
	addq	%rax, %rdi
	cmpq	%rdi, %rdx
	jnb	.L860
.L977:
	movq	64(%rsp), %r8
.L859:
	movq	88(%rsp), %rcx
	movq	%rax, %rdi
	leaq	(%rdx,%rcx), %r9
	movq	%rdx, %rcx
	.p2align 6
	.p2align 4
	.p2align 3
.L855:
	vmovsd	(%rdi), %xmm0
	addq	$8, %rcx
	addq	$16, %rdi
	vmovsd	%xmm0, -8(%rcx)
	vmovsd	-8(%rdi), %xmm0
	vmovsd	%xmm0, 248(%rcx)
	cmpq	%rcx, %r9
	jne	.L855
	addq	%r12, %rax
	addq	$512, %rdx
	addq	%r15, %rsi
	cmpq	%rdx, 136(%rsp)
	jne	.L853
	movq	%r8, %r12
	movq	56(%rsp), %r8
	.p2align 4
	.p2align 3
.L852:
	movq	%r8, 120(%rsp)
	movq	48(%rsp), %rdi
	movl	%ebx, %edx
	movq	%r12, %rsi
	vzeroupper
	call	run
	movl	44(%rsp), %eax
	vxorpd	%xmm1, %xmm1, %xmm1
	movq	120(%rsp), %r8
	vxorpd	%xmm3, %xmm3, %xmm3
	vmovapd	%ymm1, %ymm2
	testl	%eax, %eax
	jle	.L861
	movslq	%ebx, %rdx
	movq	16(%rsp), %r14
	movq	%r8, %rax
	movl	%ebx, %edi
	movq	%rdx, %rsi
	salq	$4, %rax
	movl	%ebx, %r10d
	andl	$-2, %edi
	salq	$4, %rsi
	movl	%ebx, %r11d
	movl	%edi, 104(%rsp)
	addq	%r14, %rax
	movq	%rsi, 96(%rsp)
	leal	-1(%rbx), %esi
	movq	%r8, %r9
	shrl	%r10d
	movl	%esi, 112(%rsp)
	leaq	0(,%rdx,8), %rsi
	addq	$32, %rdx
	shrl	$2, %r11d
	movq	%rsi, 88(%rsp)
	movq	32(%rsp), %rsi
	movq	%rdx, 120(%rsp)
	movq	%r8, 80(%rsp)
	movq	%r13, 72(%rsp)
	jmp	.L862
	.p2align 4,,10
	.p2align 3
.L978:
	movq	%rcx, %rdi
	salq	$9, %rdi
	leaq	(%r12,%rdi), %rdx
	cmpl	$1, 148(%rsp)
	je	.L871
	movq	120(%rsp), %r8
	salq	$6, %rcx
	addq	%rcx, %r8
	leaq	(%r12,%r8,8), %r8
	cmpq	%r8, %rax
	jnb	.L872
	movq	96(%rsp), %r8
	addq	%rax, %r8
	cmpq	%r8, %rdx
	jb	.L871
.L872:
	cmpl	$2, 112(%rsp)
	jbe	.L880
	leaq	256(%r12,%rdi), %rdi
	vmovupd	(%rdx), %ymm0
	vmovupd	(%rdi), %ymm4
	vpermpd	$68, %ymm0, %ymm5
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$68, %ymm4, %ymm6
	vpermpd	$238, %ymm4, %ymm4
	vshufpd	$12, %ymm6, %ymm5, %ymm5
	vshufpd	$12, %ymm4, %ymm0, %ymm0
	vmovupd	%ymm5, (%rax)
	vmovupd	%ymm0, 32(%rax)
	cmpl	$1, %r11d
	je	.L869
	vmovupd	32(%rdx), %ymm0
	vmovupd	32(%rdi), %ymm4
	vpermpd	$68, %ymm0, %ymm5
	vpermpd	$68, %ymm4, %ymm6
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm4, %ymm4
	vshufpd	$12, %ymm6, %ymm5, %ymm5
	vmovupd	%ymm5, 64(%rax)
	vshufpd	$12, %ymm4, %ymm0, %ymm0
	vmovupd	%ymm0, 96(%rax)
	cmpl	$2, %r11d
	je	.L869
	vmovupd	64(%rdx), %ymm0
	vmovupd	64(%rdi), %ymm4
	vpermpd	$68, %ymm0, %ymm5
	vpermpd	$68, %ymm4, %ymm6
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm4, %ymm4
	vshufpd	$12, %ymm6, %ymm5, %ymm5
	vmovupd	%ymm5, 128(%rax)
	vshufpd	$12, %ymm4, %ymm0, %ymm0
	vmovupd	%ymm0, 160(%rax)
	cmpl	$3, %r11d
	je	.L869
	vmovupd	96(%rdx), %ymm0
	vmovupd	96(%rdi), %ymm4
	vpermpd	$68, %ymm0, %ymm5
	vpermpd	$68, %ymm4, %ymm6
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm4, %ymm4
	vshufpd	$12, %ymm6, %ymm5, %ymm5
	vmovupd	%ymm5, 192(%rax)
	vshufpd	$12, %ymm4, %ymm0, %ymm0
	vmovupd	%ymm0, 224(%rax)
	cmpl	$4, %r11d
	je	.L869
	vmovupd	128(%rdx), %ymm0
	vmovupd	128(%rdi), %ymm4
	vpermpd	$68, %ymm0, %ymm5
	vpermpd	$68, %ymm4, %ymm6
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm4, %ymm4
	vshufpd	$12, %ymm6, %ymm5, %ymm5
	vmovupd	%ymm5, 256(%rax)
	vshufpd	$12, %ymm4, %ymm0, %ymm0
	vmovupd	%ymm0, 288(%rax)
	cmpl	$5, %r11d
	je	.L869
	vmovupd	160(%rdx), %ymm0
	vmovupd	160(%rdi), %ymm4
	vpermpd	$68, %ymm0, %ymm5
	vpermpd	$68, %ymm4, %ymm6
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm4, %ymm4
	vshufpd	$12, %ymm6, %ymm5, %ymm5
	vmovupd	%ymm5, 320(%rax)
	vshufpd	$12, %ymm4, %ymm0, %ymm0
	vmovupd	%ymm0, 352(%rax)
	cmpl	$6, %r11d
	je	.L869
	vmovupd	192(%rdx), %ymm0
	vmovupd	192(%rdi), %ymm4
	vpermpd	$68, %ymm0, %ymm5
	vpermpd	$68, %ymm4, %ymm6
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm4, %ymm4
	vshufpd	$12, %ymm6, %ymm5, %ymm5
	vmovupd	%ymm5, 384(%rax)
	vshufpd	$12, %ymm4, %ymm0, %ymm0
	vmovupd	%ymm0, 416(%rax)
	cmpl	$8, %r11d
	jne	.L869
	vmovupd	224(%rdx), %ymm0
	vmovupd	224(%rdi), %ymm4
	vpermpd	$68, %ymm0, %ymm5
	vpermpd	$68, %ymm4, %ymm6
	vpermpd	$238, %ymm0, %ymm0
	vpermpd	$238, %ymm4, %ymm4
	vshufpd	$12, %ymm6, %ymm5, %ymm5
	vmovupd	%ymm5, 448(%rax)
	vshufpd	$12, %ymm4, %ymm0, %ymm0
	vmovupd	%ymm0, 480(%rax)
	.p2align 4
	.p2align 3
.L875:
	addq	$4, %rsi
	addq	%r15, %r9
	addq	152(%rsp), %rax
	cmpq	128(%rsp), %rsi
	je	.L975
.L862:
	movslq	(%rsi), %rcx
	testl	%ecx, %ecx
	jns	.L978
	cmpl	$1, 148(%rsp)
	je	.L881
	vmovupd	%ymm1, (%rax)
	cmpl	$1, %r10d
	je	.L874
	vmovupd	%ymm1, 32(%rax)
	cmpl	$2, %r10d
	je	.L874
	vmovupd	%ymm1, 64(%rax)
	cmpl	$3, %r10d
	je	.L874
	vmovupd	%ymm1, 96(%rax)
	cmpl	$4, %r10d
	je	.L874
	vmovupd	%ymm1, 128(%rax)
	cmpl	$5, %r10d
	je	.L874
	vmovupd	%ymm1, 160(%rax)
	cmpl	$6, %r10d
	je	.L874
	vmovupd	%ymm1, 192(%rax)
	cmpl	$7, %r10d
	je	.L874
	vmovupd	%ymm1, 224(%rax)
	cmpl	$8, %r10d
	je	.L874
	vmovupd	%ymm1, 256(%rax)
	cmpl	$9, %r10d
	je	.L874
	vmovupd	%ymm1, 288(%rax)
	cmpl	$10, %r10d
	je	.L874
	vmovupd	%ymm2, 320(%rax)
	cmpl	$11, %r10d
	je	.L874
	vmovupd	%ymm2, 352(%rax)
	cmpl	$12, %r10d
	je	.L874
	vmovupd	%ymm2, 384(%rax)
	cmpl	$13, %r10d
	je	.L874
	vmovupd	%ymm2, 416(%rax)
	cmpl	$14, %r10d
	je	.L874
	vmovupd	%ymm2, 448(%rax)
	cmpl	$16, %r10d
	jne	.L874
	vmovupd	%ymm2, 480(%rax)
	jmp	.L875
	.p2align 4,,10
	.p2align 3
.L857:
	cmpl	%r10d, %ebx
	je	.L854
	leaq	(%rsi,%r11), %r8
	movq	120(%rsp), %rdi
	salq	$4, %r8
	vmovsd	0(%r13,%r8), %xmm0
	vmovsd	%xmm0, (%rdx,%rdi)
	vmovsd	8(%r13,%r8), %xmm0
	vmovsd	%xmm0, 256(%rdx,%rdi)
	cmpl	%r14d, %ebx
	jle	.L854
	movq	104(%rsp), %r8
	addq	%rsi, %r8
	salq	$4, %r8
	vmovsd	0(%r13,%r8), %xmm0
	vmovsd	%xmm0, 8(%rdx,%rdi)
	vmovsd	8(%r13,%r8), %xmm0
	vmovsd	%xmm0, 264(%rdx,%rdi)
	cmpl	96(%rsp), %ebx
	jle	.L854
	movq	72(%rsp), %r8
	addq	%rsi, %r8
	salq	$4, %r8
	vmovsd	0(%r13,%r8), %xmm0
	vmovsd	%xmm0, 16(%rdx,%rdi)
	vmovsd	8(%r13,%r8), %xmm0
	vmovsd	%xmm0, 272(%rdx,%rdi)
	jmp	.L854
	.p2align 4,,10
	.p2align 3
.L869:
	movl	%ebx, %r8d
	andl	$-4, %r8d
	movl	%r8d, %edi
	cmpl	%r8d, %ebx
	je	.L875
	movl	%ebx, %r13d
	subl	%r8d, %r13d
	cmpl	$1, %r13d
	je	.L864
.L868:
	addq	%rdi, %rcx
	addq	%r9, %rdi
	vmovupd	(%r12,%rcx,8), %xmm0
	salq	$4, %rdi
	vmovupd	256(%r12,%rcx,8), %xmm4
	vunpcklpd	%xmm4, %xmm0, %xmm5
	vunpckhpd	%xmm4, %xmm0, %xmm0
	vmovupd	%xmm5, (%r14,%rdi)
	vmovupd	%xmm0, 16(%r14,%rdi)
	testb	$1, %r13b
	je	.L875
	andl	$-2, %r13d
	addl	%r13d, %r8d
.L864:
	movslq	%r8d, %r8
	vmovsd	(%rdx,%r8,8), %xmm0
	leaq	(%r8,%r9), %rcx
	salq	$4, %rcx
	vmovsd	%xmm0, (%r14,%rcx)
	vmovsd	256(%rdx,%r8,8), %xmm0
	vmovsd	%xmm0, 8(%r14,%rcx)
	jmp	.L875
	.p2align 4,,10
	.p2align 3
.L874:
	movl	104(%rsp), %ecx
	movslq	%ecx, %rdx
	cmpl	%ecx, %ebx
	je	.L875
.L873:
	addq	%r9, %rdx
	salq	$4, %rdx
	vmovupd	%xmm3, (%r14,%rdx)
	jmp	.L875
	.p2align 4,,10
	.p2align 3
.L975:
	movq	80(%rsp), %r8
	movq	72(%rsp), %r13
.L861:
	addq	$32, %r8
	cmpq	24(%rsp), %r8
	jne	.L877
	vzeroupper
.L878:
	movq	%r12, %rdi
	call	free@PLT
	leaq	-40(%rbp), %rsp
	xorl	%eax, %eax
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
.L871:
	.cfi_restore_state
	movq	88(%rsp), %rcx
	leaq	(%rdx,%rcx), %rdi
	movq	%rax, %rcx
	.p2align 6
	.p2align 4
	.p2align 3
.L866:
	vmovsd	(%rdx), %xmm0
	addq	$8, %rdx
	addq	$16, %rcx
	vmovsd	%xmm0, -16(%rcx)
	vmovsd	248(%rdx), %xmm0
	vmovsd	%xmm0, -8(%rcx)
	cmpq	%rdi, %rdx
	jne	.L866
	jmp	.L875
.L973:
	movq	56(%rsp), %r8
	movq	64(%rsp), %r12
	jmp	.L852
.L880:
	movl	%ebx, %r13d
	xorl	%edi, %edi
	xorl	%r8d, %r8d
	jmp	.L868
.L881:
	xorl	%edx, %edx
	jmp	.L873
.L879:
	leaq	-40(%rbp), %rsp
	movl	$1, %eax
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE38:
	.size	ng_values, .-ng_values
	.set	.LC1,.LC3
	.section	.rodata.cst16,"aM",@progbits,16
	.align 16
.LC3:
	.long	0
	.long	-2147483648
	.long	0
	.long	0
	.section	.rodata.cst8,"aM",@progbits,8
	.align 8
.LC4:
	.long	0
	.long	-1074790400
	.section	.rodata.cst16
	.align 16
.LC5:
	.long	-1
	.long	2147483647
	.long	0
	.long	0
	.section	.rodata.cst8
	.align 8
.LC7:
	.long	-1
	.long	2146435071
	.align 8
.LC10:
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.align 8
.LC11:
	.long	0
	.long	2146959360
	.align 8
.LC12:
	.long	0
	.long	1072693248
	.align 8
.LC13:
	.long	-400107883
	.long	1041313291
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

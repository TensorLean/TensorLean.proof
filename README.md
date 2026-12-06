# TensorLean.proof

Exported Lean 4 proofs for production GPU kernels verified by TensorLean.

## Layout

Each kernel instance under `<Library>/<Kernel>/<Instance>/` contains:

- `Goal.lean` — Top-level verification entry point.
- `DataRaceFree.lean` — Data-race freedom.
- `Termination.lean` — Termination.
- `Structural.lean` — Structural safety and memory bounds.
- `Concrete.lean` — Concrete PTX lowering correspondence.
- `Functional.lean` — Functional correctness.
- `Tolerance.lean` — Floating-point tolerance.
- `BugDisproof.lean` — Formal bug disproof.
- `kernel.ptx` — Compiled PTX verified or disproved by the certificate.

## Verification

Clone [`TensorLean`](https://github.com/TensorLean/TensorLean) with submodules:

```bash
git clone --recurse-submodules https://github.com/TensorLean/TensorLean.git
cd TensorLean
lake -d lean exe cache get
lake -d proofs build FA2.flash_bwd_convert_dq_kernel.sm90_0a3cf1ea0b.Goal
python3 proofs/tools/verify.py --build
```

## Kernels

Verified instances: 169 · Bug disproofs: 33

| Library | Kernel | Verified | Bug Disproofs |
|---|---|---:|---:|
| FlashAttention-2 | [flash_bwd_convert_dq_kernel](FA2/flash_bwd_convert_dq_kernel) | 4 | — |
| FlashAttention-2 | [flash_bwd_dot_do_o_kernel](FA2/flash_bwd_dot_do_o_kernel) | 8 | 1 |
| FlashAttention-2 | [flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel](FA2/flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel) | 8 | 1 |
| FlashAttention-2 | [flash_fwd_kernel](FA2/flash_fwd_kernel) | 12 | 4 |
| FlashAttention-2 | [flash_fwd_splitkv_combine_kernel](FA2/flash_fwd_splitkv_combine_kernel) | 14 | 1 |
| FlashAttention-2 | [flash_fwd_splitkv_kernel](FA2/flash_fwd_splitkv_kernel) | 8 | 2 |
| FlashAttention-3 | [FlashAttnBwdPostprocessConvertdQ](FA3/FlashAttnBwdPostprocessConvertdQ) | 3 | — |
| FlashAttention-3 | [FlashAttnBwdPreprocess](FA3/FlashAttnBwdPreprocess) | 2 | 1 |
| FlashAttention-3 | [FlashAttnBwdSm90](FA3/FlashAttnBwdSm90) | 8 | — |
| FlashAttention-3 | [FlashAttnFwdCombine](FA3/FlashAttnFwdCombine) | 54 | 2 |
| FlashAttention-3 | [FlashAttnFwdSm90](FA3/FlashAttnFwdSm90) | 1 | 2 |
| FlashAttention-3 | [prepare_varlen_num_blocks_kernel](FA3/prepare_varlen_num_blocks_kernel) | 12 | 1 |
| FlashAttention-4 | [BlockSparsityKernel](FA4/BlockSparsityKernel) | 2 | — |
| FlashAttention-4 | [CuSeqlensToBlocksKernel](FA4/CuSeqlensToBlocksKernel) | 4 | — |
| FlashAttention-4 | [FlashAttentionBackwardPostprocess](FA4/FlashAttentionBackwardPostprocess) | 3 | — |
| FlashAttention-4 | [FlashAttentionBackwardPreprocess](FA4/FlashAttentionBackwardPreprocess) | 2 | — |
| FlashAttention-4 | [FlashAttentionBackwardSm90](FA4/FlashAttentionBackwardSm90) | 1 | — |
| FlashAttention-4 | [FlashAttentionForwardCombine](FA4/FlashAttentionForwardCombine) | 2 | — |
| FlashAttention-4 | [FlashAttentionForwardSm90](FA4/FlashAttentionForwardSm90) | 1 | — |
| FlashAttention-4 | [FlashPrepareScheduler](FA4/FlashPrepareScheduler) | 2 | — |
| DeepGEMM | [pack_fp32_into_ue8m0](DeepGEMM/pack_fp32_into_ue8m0) | 2 | 2 |
| DeepGEMM | [sm100_bf16_gemm_impl](DeepGEMM/sm100_bf16_gemm_impl) | 3 | 1 |
| DeepGEMM | [sm100_bmn_bnk_mn_gemm_impl](DeepGEMM/sm100_bmn_bnk_mn_gemm_impl) | 1 | — |
| DeepGEMM | [sm100_fp8_fp4_gemm_1d1d_impl](DeepGEMM/sm100_fp8_fp4_gemm_1d1d_impl) | 3 | 1 |
| DeepGEMM | [sm100_mqa_logits](DeepGEMM/sm100_mqa_logits) | — | 1 |
| DeepGEMM | [sm100_paged_mqa_logits](DeepGEMM/sm100_paged_mqa_logits) | — | 1 |
| DeepGEMM | [sm100_tf32_hc_prenorm_gemm_impl](DeepGEMM/sm100_tf32_hc_prenorm_gemm_impl) | 1 | — |
| DeepGEMM | [sm90_bf16_gemm_impl](DeepGEMM/sm90_bf16_gemm_impl) | 3 | 1 |
| DeepGEMM | [sm90_bmn_bnk_mn_gemm_impl](DeepGEMM/sm90_bmn_bnk_mn_gemm_impl) | 1 | — |
| DeepGEMM | [sm90_fp8_gemm_1d1d_impl](DeepGEMM/sm90_fp8_gemm_1d1d_impl) | — | 1 |
| DeepGEMM | [sm90_fp8_gemm_1d2d_impl](DeepGEMM/sm90_fp8_gemm_1d2d_impl) | — | 3 |
| DeepGEMM | [sm90_fp8_mqa_logits](DeepGEMM/sm90_fp8_mqa_logits) | — | 1 |
| DeepGEMM | [sm90_fp8_paged_mqa_logits](DeepGEMM/sm90_fp8_paged_mqa_logits) | — | 1 |
| DeepGEMM | [sm90_tf32_hc_prenorm_gemm_impl](DeepGEMM/sm90_tf32_hc_prenorm_gemm_impl) | — | 1 |
| DeepGEMM | [transpose_and_pack_fp32_into_ue8m0](DeepGEMM/transpose_and_pack_fp32_into_ue8m0) | 2 | 2 |
| DeepGEMM | [transpose_fp32](DeepGEMM/transpose_fp32) | 2 | 2 |

import PTMKindLP1NLEKE_mmkn1_v1
import PTMKindLP1NLEK_spsp1_v1
import PTMSemSym_v1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! KLiftMK1b.L931.EdgeNodesK2 (kliftMK1b, gen_edge_inv_v1.py): node-local semantics of KP_LP1NLEKE, nodes 264..395. -/

namespace KLiftMK1b.L931E

open PTM SPSP1.D3PTMN MMKN1.D3PTMN

theorem nK_264 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 264 = semAt 60 b f p KP_LP1NLEKE 33 * semAt 60 b f p KP_LP1NLEKE 262 := by
  have hk : symAt KP_LP1NLEKE 264 = (.mul (symAt KP_LP1NLEKE 33) (symAt KP_LP1NLEKE 262) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_265 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 265 = semAt 60 b f p KP_LP1NLEKE 39 * semAt 60 b f p KP_LP1NLEKE 256 := by
  have hk : symAt KP_LP1NLEKE 265 = (.mul (symAt KP_LP1NLEKE 39) (symAt KP_LP1NLEKE 256) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_266 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 266 = semAt 60 b f p KP_LP1NLEKE 39 * semAt 60 b f p KP_LP1NLEKE 262 := by
  have hk : symAt KP_LP1NLEKE 266 = (.mul (symAt KP_LP1NLEKE 39) (symAt KP_LP1NLEKE 262) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_267 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 267 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 266 := by
  have hk : symAt KP_LP1NLEKE 267 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 266) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_268 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 268 = semAt 60 b f p KP_LP1NLEKE 264 + semAt 60 b f p KP_LP1NLEKE 265 := by
  have hk : symAt KP_LP1NLEKE 268 = (.add (symAt KP_LP1NLEKE 264) (symAt KP_LP1NLEKE 265) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_269 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 269 = semAt 60 b f p KP_LP1NLEKE 268 + semAt 60 b f p KP_LP1NLEKE 267 := by
  have hk : symAt KP_LP1NLEKE 269 = (.add (symAt KP_LP1NLEKE 268) (symAt KP_LP1NLEKE 267) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_270 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 270 = semAt 60 b f p KP_LP1NLEKE 40 * semAt 60 b f p KP_LP1NLEKE 263 := by
  have hk : symAt KP_LP1NLEKE 270 = (.mul (symAt KP_LP1NLEKE 40) (symAt KP_LP1NLEKE 263) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_271 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 271 = semAt 60 b f p KP_LP1NLEKE 40 * semAt 60 b f p KP_LP1NLEKE 269 := by
  have hk : symAt KP_LP1NLEKE 271 = (.mul (symAt KP_LP1NLEKE 40) (symAt KP_LP1NLEKE 269) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_272 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 272 = semAt 60 b f p KP_LP1NLEKE 46 * semAt 60 b f p KP_LP1NLEKE 263 := by
  have hk : symAt KP_LP1NLEKE 272 = (.mul (symAt KP_LP1NLEKE 46) (symAt KP_LP1NLEKE 263) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_273 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 273 = semAt 60 b f p KP_LP1NLEKE 46 * semAt 60 b f p KP_LP1NLEKE 269 := by
  have hk : symAt KP_LP1NLEKE 273 = (.mul (symAt KP_LP1NLEKE 46) (symAt KP_LP1NLEKE 269) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_274 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 274 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 273 := by
  have hk : symAt KP_LP1NLEKE 274 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 273) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_275 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 275 = semAt 60 b f p KP_LP1NLEKE 271 + semAt 60 b f p KP_LP1NLEKE 272 := by
  have hk : symAt KP_LP1NLEKE 275 = (.add (symAt KP_LP1NLEKE 271) (symAt KP_LP1NLEKE 272) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_276 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 276 = semAt 60 b f p KP_LP1NLEKE 275 + semAt 60 b f p KP_LP1NLEKE 274 := by
  have hk : symAt KP_LP1NLEKE 276 = (.add (symAt KP_LP1NLEKE 275) (symAt KP_LP1NLEKE 274) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_277 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 277 = semAt 60 b f p KP_LP1NLEKE 57 * semAt 60 b f p KP_LP1NLEKE 270 := by
  have hk : symAt KP_LP1NLEKE 277 = (.mul (symAt KP_LP1NLEKE 57) (symAt KP_LP1NLEKE 270) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_278 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 278 = semAt 60 b f p KP_LP1NLEKE 57 * semAt 60 b f p KP_LP1NLEKE 276 := by
  have hk : symAt KP_LP1NLEKE 278 = (.mul (symAt KP_LP1NLEKE 57) (symAt KP_LP1NLEKE 276) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_279 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 279 = semAt 60 b f p KP_LP1NLEKE 63 * semAt 60 b f p KP_LP1NLEKE 270 := by
  have hk : symAt KP_LP1NLEKE 279 = (.mul (symAt KP_LP1NLEKE 63) (symAt KP_LP1NLEKE 270) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_280 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 280 = semAt 60 b f p KP_LP1NLEKE 63 * semAt 60 b f p KP_LP1NLEKE 276 := by
  have hk : symAt KP_LP1NLEKE 280 = (.mul (symAt KP_LP1NLEKE 63) (symAt KP_LP1NLEKE 276) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_281 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 281 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 280 := by
  have hk : symAt KP_LP1NLEKE 281 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 280) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_282 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 282 = semAt 60 b f p KP_LP1NLEKE 278 + semAt 60 b f p KP_LP1NLEKE 279 := by
  have hk : symAt KP_LP1NLEKE 282 = (.add (symAt KP_LP1NLEKE 278) (symAt KP_LP1NLEKE 279) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_283 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 283 = semAt 60 b f p KP_LP1NLEKE 282 + semAt 60 b f p KP_LP1NLEKE 281 := by
  have hk : symAt KP_LP1NLEKE 283 = (.add (symAt KP_LP1NLEKE 282) (symAt KP_LP1NLEKE 281) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_284 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 284 = semAt 60 b f p KP_LP1NLEKE 40 - semAt 60 b f p KP_LP1NLEKE 74 := by
  have hk : symAt KP_LP1NLEKE 284 = (.sub (symAt KP_LP1NLEKE 40) (symAt KP_LP1NLEKE 74) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_285 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 285 = semAt 60 b f p KP_LP1NLEKE 46 - semAt 60 b f p KP_LP1NLEKE 80 := by
  have hk : symAt KP_LP1NLEKE 285 = (.sub (symAt KP_LP1NLEKE 46) (symAt KP_LP1NLEKE 80) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_286 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 286 = semAt 60 b f p KP_LP1NLEKE 277 * semAt 60 b f p KP_LP1NLEKE 284 := by
  have hk : symAt KP_LP1NLEKE 286 = (.mul (symAt KP_LP1NLEKE 277) (symAt KP_LP1NLEKE 284) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_287 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 287 = semAt 60 b f p KP_LP1NLEKE 277 * semAt 60 b f p KP_LP1NLEKE 285 := by
  have hk : symAt KP_LP1NLEKE 287 = (.mul (symAt KP_LP1NLEKE 277) (symAt KP_LP1NLEKE 285) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_288 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 288 = semAt 60 b f p KP_LP1NLEKE 283 * semAt 60 b f p KP_LP1NLEKE 284 := by
  have hk : symAt KP_LP1NLEKE 288 = (.mul (symAt KP_LP1NLEKE 283) (symAt KP_LP1NLEKE 284) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_289 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 289 = semAt 60 b f p KP_LP1NLEKE 283 * semAt 60 b f p KP_LP1NLEKE 285 := by
  have hk : symAt KP_LP1NLEKE 289 = (.mul (symAt KP_LP1NLEKE 283) (symAt KP_LP1NLEKE 285) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_290 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 290 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 289 := by
  have hk : symAt KP_LP1NLEKE 290 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 289) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_291 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 291 = semAt 60 b f p KP_LP1NLEKE 287 + semAt 60 b f p KP_LP1NLEKE 288 := by
  have hk : symAt KP_LP1NLEKE 291 = (.add (symAt KP_LP1NLEKE 287) (symAt KP_LP1NLEKE 288) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_292 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 292 = semAt 60 b f p KP_LP1NLEKE 291 + semAt 60 b f p KP_LP1NLEKE 290 := by
  have hk : symAt KP_LP1NLEKE 292 = (.add (symAt KP_LP1NLEKE 291) (symAt KP_LP1NLEKE 290) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_293 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 293 = semAt 60 b f p KP_LP1NLEKE 247 + semAt 60 b f p KP_LP1NLEKE 286 := by
  have hk : symAt KP_LP1NLEKE 293 = (.add (symAt KP_LP1NLEKE 247) (symAt KP_LP1NLEKE 286) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_294 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 294 = semAt 60 b f p KP_LP1NLEKE 248 + semAt 60 b f p KP_LP1NLEKE 292 := by
  have hk : symAt KP_LP1NLEKE 294 = (.add (symAt KP_LP1NLEKE 248) (symAt KP_LP1NLEKE 292) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_295 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 295 = semAt 60 b f p KP_LP1NLEKE 178 * semAt 60 b f p KP_LP1NLEKE 293 := by
  have hk : symAt KP_LP1NLEKE 295 = (.mul (symAt KP_LP1NLEKE 178) (symAt KP_LP1NLEKE 293) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_296 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 296 = semAt 60 b f p KP_LP1NLEKE 178 * semAt 60 b f p KP_LP1NLEKE 294 := by
  have hk : symAt KP_LP1NLEKE 296 = (.mul (symAt KP_LP1NLEKE 178) (symAt KP_LP1NLEKE 294) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_297 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 297 = semAt 60 b f p KP_LP1NLEKE 179 * semAt 60 b f p KP_LP1NLEKE 293 := by
  have hk : symAt KP_LP1NLEKE 297 = (.mul (symAt KP_LP1NLEKE 179) (symAt KP_LP1NLEKE 293) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_298 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 298 = semAt 60 b f p KP_LP1NLEKE 179 * semAt 60 b f p KP_LP1NLEKE 294 := by
  have hk : symAt KP_LP1NLEKE 298 = (.mul (symAt KP_LP1NLEKE 179) (symAt KP_LP1NLEKE 294) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_299 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 299 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 298 := by
  have hk : symAt KP_LP1NLEKE 299 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 298) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_300 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 300 = semAt 60 b f p KP_LP1NLEKE 296 + semAt 60 b f p KP_LP1NLEKE 297 := by
  have hk : symAt KP_LP1NLEKE 300 = (.add (symAt KP_LP1NLEKE 296) (symAt KP_LP1NLEKE 297) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_301 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 301 = semAt 60 b f p KP_LP1NLEKE 300 + semAt 60 b f p KP_LP1NLEKE 299 := by
  have hk : symAt KP_LP1NLEKE 301 = (.add (symAt KP_LP1NLEKE 300) (symAt KP_LP1NLEKE 299) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_302 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 302 = semAt 60 b f p KP_LP1NLEKE 17 * semAt 60 b f p KP_LP1NLEKE 81 := by
  have hk : symAt KP_LP1NLEKE 302 = (.mul (symAt KP_LP1NLEKE 17) (symAt KP_LP1NLEKE 81) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_303 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 303 = semAt 60 b f p KP_LP1NLEKE 17 * semAt 60 b f p KP_LP1NLEKE 87 := by
  have hk : symAt KP_LP1NLEKE 303 = (.mul (symAt KP_LP1NLEKE 17) (symAt KP_LP1NLEKE 87) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_304 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 304 = semAt 60 b f p KP_LP1NLEKE 24 * semAt 60 b f p KP_LP1NLEKE 81 := by
  have hk : symAt KP_LP1NLEKE 304 = (.mul (symAt KP_LP1NLEKE 24) (symAt KP_LP1NLEKE 81) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_305 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 305 = semAt 60 b f p KP_LP1NLEKE 24 * semAt 60 b f p KP_LP1NLEKE 87 := by
  have hk : symAt KP_LP1NLEKE 305 = (.mul (symAt KP_LP1NLEKE 24) (symAt KP_LP1NLEKE 87) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_306 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 306 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 305 := by
  have hk : symAt KP_LP1NLEKE 306 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 305) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_307 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 307 = semAt 60 b f p KP_LP1NLEKE 303 + semAt 60 b f p KP_LP1NLEKE 304 := by
  have hk : symAt KP_LP1NLEKE 307 = (.add (symAt KP_LP1NLEKE 303) (symAt KP_LP1NLEKE 304) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_308 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 308 = semAt 60 b f p KP_LP1NLEKE 307 + semAt 60 b f p KP_LP1NLEKE 306 := by
  have hk : symAt KP_LP1NLEKE 308 = (.add (symAt KP_LP1NLEKE 307) (symAt KP_LP1NLEKE 306) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_309 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 309 = semAt 60 b f p KP_LP1NLEKE 29 * semAt 60 b f p KP_LP1NLEKE 302 := by
  have hk : symAt KP_LP1NLEKE 309 = (.mul (symAt KP_LP1NLEKE 29) (symAt KP_LP1NLEKE 302) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_310 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 310 = semAt 60 b f p KP_LP1NLEKE 29 * semAt 60 b f p KP_LP1NLEKE 308 := by
  have hk : symAt KP_LP1NLEKE 310 = (.mul (symAt KP_LP1NLEKE 29) (symAt KP_LP1NLEKE 308) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_311 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 311 = semAt 60 b f p KP_LP1NLEKE 30 * semAt 60 b f p KP_LP1NLEKE 302 := by
  have hk : symAt KP_LP1NLEKE 311 = (.mul (symAt KP_LP1NLEKE 30) (symAt KP_LP1NLEKE 302) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_312 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 312 = semAt 60 b f p KP_LP1NLEKE 30 * semAt 60 b f p KP_LP1NLEKE 308 := by
  have hk : symAt KP_LP1NLEKE 312 = (.mul (symAt KP_LP1NLEKE 30) (symAt KP_LP1NLEKE 308) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_313 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 313 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 312 := by
  have hk : symAt KP_LP1NLEKE 313 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 312) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_314 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 314 = semAt 60 b f p KP_LP1NLEKE 310 + semAt 60 b f p KP_LP1NLEKE 311 := by
  have hk : symAt KP_LP1NLEKE 314 = (.add (symAt KP_LP1NLEKE 310) (symAt KP_LP1NLEKE 311) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_315 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 315 = semAt 60 b f p KP_LP1NLEKE 314 + semAt 60 b f p KP_LP1NLEKE 313 := by
  have hk : symAt KP_LP1NLEKE 315 = (.add (symAt KP_LP1NLEKE 314) (symAt KP_LP1NLEKE 313) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_316 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 316 = semAt 60 b f p KP_LP1NLEKE 33 * semAt 60 b f p KP_LP1NLEKE 309 := by
  have hk : symAt KP_LP1NLEKE 316 = (.mul (symAt KP_LP1NLEKE 33) (symAt KP_LP1NLEKE 309) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_317 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 317 = semAt 60 b f p KP_LP1NLEKE 33 * semAt 60 b f p KP_LP1NLEKE 315 := by
  have hk : symAt KP_LP1NLEKE 317 = (.mul (symAt KP_LP1NLEKE 33) (symAt KP_LP1NLEKE 315) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_318 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 318 = semAt 60 b f p KP_LP1NLEKE 39 * semAt 60 b f p KP_LP1NLEKE 309 := by
  have hk : symAt KP_LP1NLEKE 318 = (.mul (symAt KP_LP1NLEKE 39) (symAt KP_LP1NLEKE 309) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_319 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 319 = semAt 60 b f p KP_LP1NLEKE 39 * semAt 60 b f p KP_LP1NLEKE 315 := by
  have hk : symAt KP_LP1NLEKE 319 = (.mul (symAt KP_LP1NLEKE 39) (symAt KP_LP1NLEKE 315) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_320 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 320 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 319 := by
  have hk : symAt KP_LP1NLEKE 320 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 319) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_321 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 321 = semAt 60 b f p KP_LP1NLEKE 317 + semAt 60 b f p KP_LP1NLEKE 318 := by
  have hk : symAt KP_LP1NLEKE 321 = (.add (symAt KP_LP1NLEKE 317) (symAt KP_LP1NLEKE 318) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_322 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 322 = semAt 60 b f p KP_LP1NLEKE 321 + semAt 60 b f p KP_LP1NLEKE 320 := by
  have hk : symAt KP_LP1NLEKE 322 = (.add (symAt KP_LP1NLEKE 321) (symAt KP_LP1NLEKE 320) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_323 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 323 = semAt 60 b f p KP_LP1NLEKE 88 * semAt 60 b f p KP_LP1NLEKE 208 := by
  have hk : symAt KP_LP1NLEKE 323 = (.mul (symAt KP_LP1NLEKE 88) (symAt KP_LP1NLEKE 208) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_324 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 324 = semAt 60 b f p KP_LP1NLEKE 88 * semAt 60 b f p KP_LP1NLEKE 209 := by
  have hk : symAt KP_LP1NLEKE 324 = (.mul (symAt KP_LP1NLEKE 88) (symAt KP_LP1NLEKE 209) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_325 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 325 = semAt 60 b f p KP_LP1NLEKE 94 * semAt 60 b f p KP_LP1NLEKE 208 := by
  have hk : symAt KP_LP1NLEKE 325 = (.mul (symAt KP_LP1NLEKE 94) (symAt KP_LP1NLEKE 208) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_326 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 326 = semAt 60 b f p KP_LP1NLEKE 94 * semAt 60 b f p KP_LP1NLEKE 209 := by
  have hk : symAt KP_LP1NLEKE 326 = (.mul (symAt KP_LP1NLEKE 94) (symAt KP_LP1NLEKE 209) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_327 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 327 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 326 := by
  have hk : symAt KP_LP1NLEKE 327 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 326) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_328 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 328 = semAt 60 b f p KP_LP1NLEKE 324 + semAt 60 b f p KP_LP1NLEKE 325 := by
  have hk : symAt KP_LP1NLEKE 328 = (.add (symAt KP_LP1NLEKE 324) (symAt KP_LP1NLEKE 325) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_329 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 329 = semAt 60 b f p KP_LP1NLEKE 328 + semAt 60 b f p KP_LP1NLEKE 327 := by
  have hk : symAt KP_LP1NLEKE 329 = (.add (symAt KP_LP1NLEKE 328) (symAt KP_LP1NLEKE 327) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_330 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 330 = semAt 60 b f p KP_LP1NLEKE 95 * semAt 60 b f p KP_LP1NLEKE 284 := by
  have hk : symAt KP_LP1NLEKE 330 = (.mul (symAt KP_LP1NLEKE 95) (symAt KP_LP1NLEKE 284) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_331 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 331 = semAt 60 b f p KP_LP1NLEKE 95 * semAt 60 b f p KP_LP1NLEKE 285 := by
  have hk : symAt KP_LP1NLEKE 331 = (.mul (symAt KP_LP1NLEKE 95) (symAt KP_LP1NLEKE 285) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_332 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 332 = semAt 60 b f p KP_LP1NLEKE 101 * semAt 60 b f p KP_LP1NLEKE 284 := by
  have hk : symAt KP_LP1NLEKE 332 = (.mul (symAt KP_LP1NLEKE 101) (symAt KP_LP1NLEKE 284) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_333 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 333 = semAt 60 b f p KP_LP1NLEKE 101 * semAt 60 b f p KP_LP1NLEKE 285 := by
  have hk : symAt KP_LP1NLEKE 333 = (.mul (symAt KP_LP1NLEKE 101) (symAt KP_LP1NLEKE 285) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_334 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 334 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 333 := by
  have hk : symAt KP_LP1NLEKE 334 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 333) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_335 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 335 = semAt 60 b f p KP_LP1NLEKE 331 + semAt 60 b f p KP_LP1NLEKE 332 := by
  have hk : symAt KP_LP1NLEKE 335 = (.add (symAt KP_LP1NLEKE 331) (symAt KP_LP1NLEKE 332) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_336 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 336 = semAt 60 b f p KP_LP1NLEKE 335 + semAt 60 b f p KP_LP1NLEKE 334 := by
  have hk : symAt KP_LP1NLEKE 336 = (.add (symAt KP_LP1NLEKE 335) (symAt KP_LP1NLEKE 334) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_337 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 337 = semAt 60 b f p KP_LP1NLEKE 323 - semAt 60 b f p KP_LP1NLEKE 330 := by
  have hk : symAt KP_LP1NLEKE 337 = (.sub (symAt KP_LP1NLEKE 323) (symAt KP_LP1NLEKE 330) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_338 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 338 = semAt 60 b f p KP_LP1NLEKE 329 - semAt 60 b f p KP_LP1NLEKE 336 := by
  have hk : symAt KP_LP1NLEKE 338 = (.sub (symAt KP_LP1NLEKE 329) (symAt KP_LP1NLEKE 336) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_339 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 339 = semAt 60 b f p KP_LP1NLEKE 167 * semAt 60 b f p KP_LP1NLEKE 171 := by
  have hk : symAt KP_LP1NLEKE 339 = (.mul (symAt KP_LP1NLEKE 167) (symAt KP_LP1NLEKE 171) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_340 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 340 = semAt 60 b f p KP_LP1NLEKE 167 * semAt 60 b f p KP_LP1NLEKE 177 := by
  have hk : symAt KP_LP1NLEKE 340 = (.mul (symAt KP_LP1NLEKE 167) (symAt KP_LP1NLEKE 177) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_341 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 341 = semAt 60 b f p KP_LP1NLEKE 168 * semAt 60 b f p KP_LP1NLEKE 171 := by
  have hk : symAt KP_LP1NLEKE 341 = (.mul (symAt KP_LP1NLEKE 168) (symAt KP_LP1NLEKE 171) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_342 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 342 = semAt 60 b f p KP_LP1NLEKE 168 * semAt 60 b f p KP_LP1NLEKE 177 := by
  have hk : symAt KP_LP1NLEKE 342 = (.mul (symAt KP_LP1NLEKE 168) (symAt KP_LP1NLEKE 177) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_343 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 343 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 342 := by
  have hk : symAt KP_LP1NLEKE 343 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 342) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_344 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 344 = semAt 60 b f p KP_LP1NLEKE 340 + semAt 60 b f p KP_LP1NLEKE 341 := by
  have hk : symAt KP_LP1NLEKE 344 = (.add (symAt KP_LP1NLEKE 340) (symAt KP_LP1NLEKE 341) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_345 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 345 = semAt 60 b f p KP_LP1NLEKE 344 + semAt 60 b f p KP_LP1NLEKE 343 := by
  have hk : symAt KP_LP1NLEKE 345 = (.add (symAt KP_LP1NLEKE 344) (symAt KP_LP1NLEKE 343) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_346 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 346 = semAt 60 b f p KP_LP1NLEKE 337 - semAt 60 b f p KP_LP1NLEKE 339 := by
  have hk : symAt KP_LP1NLEKE 346 = (.sub (symAt KP_LP1NLEKE 337) (symAt KP_LP1NLEKE 339) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_347 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 347 = semAt 60 b f p KP_LP1NLEKE 338 - semAt 60 b f p KP_LP1NLEKE 345 := by
  have hk : symAt KP_LP1NLEKE 347 = (.sub (symAt KP_LP1NLEKE 338) (symAt KP_LP1NLEKE 345) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_348 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 348 = semAt 60 b f p KP_LP1NLEKE 316 * semAt 60 b f p KP_LP1NLEKE 346 := by
  have hk : symAt KP_LP1NLEKE 348 = (.mul (symAt KP_LP1NLEKE 316) (symAt KP_LP1NLEKE 346) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_349 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 349 = semAt 60 b f p KP_LP1NLEKE 316 * semAt 60 b f p KP_LP1NLEKE 347 := by
  have hk : symAt KP_LP1NLEKE 349 = (.mul (symAt KP_LP1NLEKE 316) (symAt KP_LP1NLEKE 347) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_350 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 350 = semAt 60 b f p KP_LP1NLEKE 322 * semAt 60 b f p KP_LP1NLEKE 346 := by
  have hk : symAt KP_LP1NLEKE 350 = (.mul (symAt KP_LP1NLEKE 322) (symAt KP_LP1NLEKE 346) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_351 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 351 = semAt 60 b f p KP_LP1NLEKE 322 * semAt 60 b f p KP_LP1NLEKE 347 := by
  have hk : symAt KP_LP1NLEKE 351 = (.mul (symAt KP_LP1NLEKE 322) (symAt KP_LP1NLEKE 347) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_352 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 352 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 351 := by
  have hk : symAt KP_LP1NLEKE 352 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 351) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_353 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 353 = semAt 60 b f p KP_LP1NLEKE 349 + semAt 60 b f p KP_LP1NLEKE 350 := by
  have hk : symAt KP_LP1NLEKE 353 = (.add (symAt KP_LP1NLEKE 349) (symAt KP_LP1NLEKE 350) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_354 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 354 = semAt 60 b f p KP_LP1NLEKE 353 + semAt 60 b f p KP_LP1NLEKE 352 := by
  have hk : symAt KP_LP1NLEKE 354 = (.add (symAt KP_LP1NLEKE 353) (symAt KP_LP1NLEKE 352) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_355 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 355 = semAt 60 b f p KP_LP1NLEKE 295 + semAt 60 b f p KP_LP1NLEKE 348 := by
  have hk : symAt KP_LP1NLEKE 355 = (.add (symAt KP_LP1NLEKE 295) (symAt KP_LP1NLEKE 348) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_356 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 356 = semAt 60 b f p KP_LP1NLEKE 301 + semAt 60 b f p KP_LP1NLEKE 354 := by
  have hk : symAt KP_LP1NLEKE 356 = (.add (symAt KP_LP1NLEKE 301) (symAt KP_LP1NLEKE 354) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_357 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 357 = semAt 60 b f p KP_LP1NLEKE 40 * semAt 60 b f p KP_LP1NLEKE 123 := by
  have hk : symAt KP_LP1NLEKE 357 = (.mul (symAt KP_LP1NLEKE 40) (symAt KP_LP1NLEKE 123) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_358 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 358 = semAt 60 b f p KP_LP1NLEKE 40 * semAt 60 b f p KP_LP1NLEKE 129 := by
  have hk : symAt KP_LP1NLEKE 358 = (.mul (symAt KP_LP1NLEKE 40) (symAt KP_LP1NLEKE 129) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_359 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 359 = semAt 60 b f p KP_LP1NLEKE 46 * semAt 60 b f p KP_LP1NLEKE 123 := by
  have hk : symAt KP_LP1NLEKE 359 = (.mul (symAt KP_LP1NLEKE 46) (symAt KP_LP1NLEKE 123) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_360 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 360 = semAt 60 b f p KP_LP1NLEKE 46 * semAt 60 b f p KP_LP1NLEKE 129 := by
  have hk : symAt KP_LP1NLEKE 360 = (.mul (symAt KP_LP1NLEKE 46) (symAt KP_LP1NLEKE 129) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_361 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 361 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 360 := by
  have hk : symAt KP_LP1NLEKE 361 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 360) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_362 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 362 = semAt 60 b f p KP_LP1NLEKE 358 + semAt 60 b f p KP_LP1NLEKE 359 := by
  have hk : symAt KP_LP1NLEKE 362 = (.add (symAt KP_LP1NLEKE 358) (symAt KP_LP1NLEKE 359) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_363 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 363 = semAt 60 b f p KP_LP1NLEKE 362 + semAt 60 b f p KP_LP1NLEKE 361 := by
  have hk : symAt KP_LP1NLEKE 363 = (.add (symAt KP_LP1NLEKE 362) (symAt KP_LP1NLEKE 361) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_364 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 364 = semAt 60 b f p KP_LP1NLEKE 33 * semAt 60 b f p KP_LP1NLEKE 357 := by
  have hk : symAt KP_LP1NLEKE 364 = (.mul (symAt KP_LP1NLEKE 33) (symAt KP_LP1NLEKE 357) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_365 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 365 = semAt 60 b f p KP_LP1NLEKE 33 * semAt 60 b f p KP_LP1NLEKE 363 := by
  have hk : symAt KP_LP1NLEKE 365 = (.mul (symAt KP_LP1NLEKE 33) (symAt KP_LP1NLEKE 363) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_366 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 366 = semAt 60 b f p KP_LP1NLEKE 39 * semAt 60 b f p KP_LP1NLEKE 357 := by
  have hk : symAt KP_LP1NLEKE 366 = (.mul (symAt KP_LP1NLEKE 39) (symAt KP_LP1NLEKE 357) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_367 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 367 = semAt 60 b f p KP_LP1NLEKE 39 * semAt 60 b f p KP_LP1NLEKE 363 := by
  have hk : symAt KP_LP1NLEKE 367 = (.mul (symAt KP_LP1NLEKE 39) (symAt KP_LP1NLEKE 363) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_368 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 368 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 367 := by
  have hk : symAt KP_LP1NLEKE 368 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 367) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_369 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 369 = semAt 60 b f p KP_LP1NLEKE 365 + semAt 60 b f p KP_LP1NLEKE 366 := by
  have hk : symAt KP_LP1NLEKE 369 = (.add (symAt KP_LP1NLEKE 365) (symAt KP_LP1NLEKE 366) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_370 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 370 = semAt 60 b f p KP_LP1NLEKE 369 + semAt 60 b f p KP_LP1NLEKE 368 := by
  have hk : symAt KP_LP1NLEKE 370 = (.add (symAt KP_LP1NLEKE 369) (symAt KP_LP1NLEKE 368) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_371 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 371 = semAt 60 b f p KP_LP1NLEKE 56 * semAt 60 b f p KP_LP1NLEKE 364 := by
  have hk : symAt KP_LP1NLEKE 371 = (.mul (symAt KP_LP1NLEKE 56) (symAt KP_LP1NLEKE 364) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_372 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 372 = semAt 60 b f p KP_LP1NLEKE 56 * semAt 60 b f p KP_LP1NLEKE 370 := by
  have hk : symAt KP_LP1NLEKE 372 = (.mul (symAt KP_LP1NLEKE 56) (symAt KP_LP1NLEKE 370) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_373 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 373 = semAt 60 b f p KP_LP1NLEKE 55 * semAt 60 b f p KP_LP1NLEKE 364 := by
  have hk : symAt KP_LP1NLEKE 373 = (.mul (symAt KP_LP1NLEKE 55) (symAt KP_LP1NLEKE 364) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_374 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 374 = semAt 60 b f p KP_LP1NLEKE 55 * semAt 60 b f p KP_LP1NLEKE 370 := by
  have hk : symAt KP_LP1NLEKE 374 = (.mul (symAt KP_LP1NLEKE 55) (symAt KP_LP1NLEKE 370) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_375 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 375 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 374 := by
  have hk : symAt KP_LP1NLEKE 375 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 374) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_376 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 376 = semAt 60 b f p KP_LP1NLEKE 372 + semAt 60 b f p KP_LP1NLEKE 373 := by
  have hk : symAt KP_LP1NLEKE 376 = (.add (symAt KP_LP1NLEKE 372) (symAt KP_LP1NLEKE 373) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_377 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 377 = semAt 60 b f p KP_LP1NLEKE 376 + semAt 60 b f p KP_LP1NLEKE 375 := by
  have hk : symAt KP_LP1NLEKE 377 = (.add (symAt KP_LP1NLEKE 376) (symAt KP_LP1NLEKE 375) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_378 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 378 = semAt 60 b f p KP_LP1NLEKE 40 * semAt 60 b f p KP_LP1NLEKE 180 := by
  have hk : symAt KP_LP1NLEKE 378 = (.mul (symAt KP_LP1NLEKE 40) (symAt KP_LP1NLEKE 180) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_379 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 379 = semAt 60 b f p KP_LP1NLEKE 40 * semAt 60 b f p KP_LP1NLEKE 186 := by
  have hk : symAt KP_LP1NLEKE 379 = (.mul (symAt KP_LP1NLEKE 40) (symAt KP_LP1NLEKE 186) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_380 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 380 = semAt 60 b f p KP_LP1NLEKE 46 * semAt 60 b f p KP_LP1NLEKE 180 := by
  have hk : symAt KP_LP1NLEKE 380 = (.mul (symAt KP_LP1NLEKE 46) (symAt KP_LP1NLEKE 180) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_381 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 381 = semAt 60 b f p KP_LP1NLEKE 46 * semAt 60 b f p KP_LP1NLEKE 186 := by
  have hk : symAt KP_LP1NLEKE 381 = (.mul (symAt KP_LP1NLEKE 46) (symAt KP_LP1NLEKE 186) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_382 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 382 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 381 := by
  have hk : symAt KP_LP1NLEKE 382 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 381) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_383 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 383 = semAt 60 b f p KP_LP1NLEKE 379 + semAt 60 b f p KP_LP1NLEKE 380 := by
  have hk : symAt KP_LP1NLEKE 383 = (.add (symAt KP_LP1NLEKE 379) (symAt KP_LP1NLEKE 380) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_384 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 384 = semAt 60 b f p KP_LP1NLEKE 383 + semAt 60 b f p KP_LP1NLEKE 382 := by
  have hk : symAt KP_LP1NLEKE 384 = (.add (symAt KP_LP1NLEKE 383) (symAt KP_LP1NLEKE 382) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_385 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 385 = semAt 60 b f p KP_LP1NLEKE 57 * semAt 60 b f p KP_LP1NLEKE 378 := by
  have hk : symAt KP_LP1NLEKE 385 = (.mul (symAt KP_LP1NLEKE 57) (symAt KP_LP1NLEKE 378) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_386 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 386 = semAt 60 b f p KP_LP1NLEKE 57 * semAt 60 b f p KP_LP1NLEKE 384 := by
  have hk : symAt KP_LP1NLEKE 386 = (.mul (symAt KP_LP1NLEKE 57) (symAt KP_LP1NLEKE 384) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_387 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 387 = semAt 60 b f p KP_LP1NLEKE 63 * semAt 60 b f p KP_LP1NLEKE 378 := by
  have hk : symAt KP_LP1NLEKE 387 = (.mul (symAt KP_LP1NLEKE 63) (symAt KP_LP1NLEKE 378) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_388 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 388 = semAt 60 b f p KP_LP1NLEKE 63 * semAt 60 b f p KP_LP1NLEKE 384 := by
  have hk : symAt KP_LP1NLEKE 388 = (.mul (symAt KP_LP1NLEKE 63) (symAt KP_LP1NLEKE 384) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_389 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 389 = semAt 60 b f p KP_LP1NLEKE 4 * semAt 60 b f p KP_LP1NLEKE 388 := by
  have hk : symAt KP_LP1NLEKE 389 = (.mul (symAt KP_LP1NLEKE 4) (symAt KP_LP1NLEKE 388) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_390 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 390 = semAt 60 b f p KP_LP1NLEKE 386 + semAt 60 b f p KP_LP1NLEKE 387 := by
  have hk : symAt KP_LP1NLEKE 390 = (.add (symAt KP_LP1NLEKE 386) (symAt KP_LP1NLEKE 387) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_391 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 391 = semAt 60 b f p KP_LP1NLEKE 390 + semAt 60 b f p KP_LP1NLEKE 389 := by
  have hk : symAt KP_LP1NLEKE 391 = (.add (symAt KP_LP1NLEKE 390) (symAt KP_LP1NLEKE 389) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_392 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 392 = semAt 60 b f p KP_LP1NLEKE 13 * semAt 60 b f p KP_LP1NLEKE 385 := by
  have hk : symAt KP_LP1NLEKE 392 = (.mul (symAt KP_LP1NLEKE 13) (symAt KP_LP1NLEKE 385) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_393 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 393 = semAt 60 b f p KP_LP1NLEKE 13 * semAt 60 b f p KP_LP1NLEKE 391 := by
  have hk : symAt KP_LP1NLEKE 393 = (.mul (symAt KP_LP1NLEKE 13) (symAt KP_LP1NLEKE 391) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_394 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 394 = semAt 60 b f p KP_LP1NLEKE 20 * semAt 60 b f p KP_LP1NLEKE 385 := by
  have hk : symAt KP_LP1NLEKE 394 = (.mul (symAt KP_LP1NLEKE 20) (symAt KP_LP1NLEKE 385) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nK_395 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p KP_LP1NLEKE 395 = semAt 60 b f p KP_LP1NLEKE 20 * semAt 60 b f p KP_LP1NLEKE 391 := by
  have hk : symAt KP_LP1NLEKE 395 = (.mul (symAt KP_LP1NLEKE 20) (symAt KP_LP1NLEKE 391) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
end KLiftMK1b.L931E

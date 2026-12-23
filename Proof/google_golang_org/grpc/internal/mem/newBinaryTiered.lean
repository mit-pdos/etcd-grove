/-
Proof of `Spec/google_golang_org/grpc/internal/mem/newBinaryTiered.lean` (grpc-mem, 2026-11-26): the
exponents sorted (`slices.Sort` at `uint8`) and compacted (the model's `compactExponents`) stay at most
`62`, so the loop never takes its `fmt.Errorf` branch and indexes the two 63-entry tables
(`slices.Repeat([]int{-1}, 63)`) in range; the two gap-filling loops index them in range too.
-/
module

public import Spec.google_golang_org.grpc.internal.mem.newBinaryTiered
public import Spec.google_golang_org.grpc.internal.mem.compactExponents
public import Perennial.Spec.slices.Repeat
public import Perennial.Proof.slices.Results

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The builtin `max` of two `int`s: one of them, at least both. -/
theorem grpc.internal.mem.max.wp_proofInt (x y : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [go.int, go.int])) (Val #x)) (Val #y))
    {{ (m : w64), RET #m; ⌜(m = x ∨ m = y) ∧ sint.Z x ≤ sint.Z m ∧ sint.Z y ≤ sint.Z m⌝ }} := by
  wp_start
  wp_if_destruct
  · iapply HΦ; ipureintro; refine ⟨Or.inl rfl, Int.le_refl _, ?_⟩; word
  · iapply HΦ; ipureintro; refine ⟨Or.inr rfl, ?_, Int.le_refl _⟩; word

end proof

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.internal.mem.Assumptions]

theorem grpc.internal.mem.newBinaryTiered.wp_proof
    (wp_compactExponents : grpc.internal.mem.compactExponents.spec (GF := GF) (hG := hG))
    (wp_Repeat : _root_.Perennial.slices.Repeat.spec (GF := GF) (hG := hG)) :
    grpc.internal.mem.newBinaryTiered.spec (GF := GF) (hG := hG) := by
  intro f fb fm s xs Hxs Hlen
  wp_start as ⟨Hs, #Hfb, #Hf⟩
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.google_golang_org.grpc.internal.mem $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, #Hbits, -⟩
  iapply wp_fupd
  ihave #Hfact : (_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.mem.internalMemInit
      (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.mem.internalMemInit
  icases Hfact with ⟨#HuintSize, -⟩
  wp_auto
  wp_apply _root_.Perennial.slices.wp_Sort_uint8 s xs $$ [Hs] as %xs1 ⟨Hs, %Hperm, %-⟩
  · iframe Hs; iframe #; ipureintro; exact Hlen
  try wp_auto
  wp_apply wp_compactExponents s xs1 $$ [Hs] as %s2 %ys ⟨Hs2, %Hys⟩
  · iexact Hs
  have Hys62 : ∀ y ∈ ys, uint.Z y ≤ 62 := fun y hy => Hxs y (Hperm.mem_iff.2 (Hys y hy))
  try wp_auto
  rw [show W64 64 - W64 2 = W64 62 from rfl]
  wp_apply (wp_slice_literal (V := w64) (l := _)); isplitr; (· ipureintro; rfl); iintro %l1 ⟨L1, -⟩
  try wp_auto
  wp_apply wp_Repeat (V := w64) _ (DFrac.own 1) [W64 (-1)] (W64 62 + W64 1) (by word) (by simp; word)
    $$ [L1] as %a1 ⟨-, Ha1, -⟩
  · iexact L1
  try wp_auto
  wp_apply (wp_slice_literal (V := w64) (l := _)); isplitr; (· ipureintro; rfl); iintro %l2 ⟨L2, -⟩
  try wp_auto
  wp_apply wp_Repeat (V := w64) _ (DFrac.own 1) [W64 (-1)] (W64 62 + W64 1) (by word) (by simp; word)
    $$ [L2] as %a2 ⟨-, Ha2, -⟩
  · iexact L2
  try wp_auto
  have h63 : ((List.replicate (sint.nat (W64 62 + W64 1)) [W64 (-1)]).flatten).length = 63 := by
    simp; rfl
  have ht0 : (List.replicate (sint.nat (W64 62 + W64 1)) [W64 (-1)]).flatten =
      List.replicate 63 (W64 (-1)) := by
    rw [show sint.nat (W64 62 + W64 1) = 63 from rfl]; simp
  generalize ht0g : (List.replicate (sint.nat (W64 62 + W64 1)) [W64 (-1)]).flatten = t0 at h63 ⊢
  rw [ht0g] at ht0
  ihave %Hys := ownSlice_len _ _ _ $$ Hs2
  wp_apply wp_slice_make3 (V := GoInterface) (W64 0) s2.len ⟨by word, by word⟩ as %pl ⟨Hpl, Hplc, -⟩
  try wp_auto
  irename i => rI
  irename i => ui
  rename_i ui_ptr
  -- the loop over the exponents: the tables keep 63 entries, the pools grow, with their sizes `ts`
  ihave IH : iprop(∃ (n : w64) (t1 t2 : List w64) (pl' : GoSlice) (ps : List GoInterface) (e : w8)
      (ii mt : w64) (ts : List Int),
      "rI" ∷ i_ptr ↦ n ∗ "Hs2" ∷ s2 ↦* ys ∗
      "Ha1" ∷ a1 ↦* t1 ∗ "Ha2" ∷ a2 ↦* t2 ∗
      "pools" ∷ pools_ptr ↦ pl' ∗ "Hpl" ∷ pl' ↦* ps ∗ "Hplc" ∷ ownSliceCap GoInterface pl' (DFrac.own 1) ∗
      "exp" ∷ exp_ptr ↦ e ∗ "ui" ∷ ui_ptr ↦ ii ∗ "maxTier" ∷ maxTier_ptr ↦ mt ∗
      "#Hts" ∷ ([∗list] i ↦ p ∈ ps, grpc.internal.mem.isTier p (ts.getD i 0)) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z s2.len ∧ t1.length = 63 ∧ t2.length = 63⌝ ∗
      "%Hinv" ∷ ⌜grpc.internal.mem.tieredLoopInv t1 t2 ts ∧ ps.length = ts.length ∧
        (ts.length : Int) = sint.Z n ∧ (∀ t ∈ ts, t ≤ sint.Z mt) ∧ (sint.Z mt = 0 ∨ sint.Z mt ∈ ts) ∧
        0 ≤ sint.Z mt ∧ sint.Z mt ≤ 2 ^ 62⌝)
    $$ [rI Hs2 Ha1 Ha2 pools Hpl Hplc exp ui maxTier]
  · iexists (W64 0), t0, t0, pl, _, _, _, _, []
    iframe
    isplitl []
    · simp only [List.replicate]; iapply BigSepL.bigSepL_nil.2; itrivial
    ipureintro
    subst ht0
    refine ⟨⟨by word, by word, h63, h63⟩, grpc.internal.mem.tieredLoopInv_init, by simp, by simp,
      by simp, Or.inl rfl, by word, by word⟩
  wp_for IH
  wp_if_destruct
  · obtain ⟨Hn0, Hnl, Ht1, Ht2⟩ := Hn
    obtain ⟨HLI, Hpsl, Htsl, Hmax, Hmt, Hmt0, Hmt62⟩ := Hinv
    have Hif' : sint.Z n < sint.Z s2.len := by simpa using Hif
    obtain ⟨e0, He0⟩ : ∃ y, ys[(sint.Z n).toNat]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by word)⟩
    have He62 : uint.Z e0 ≤ 62 := Hys62 e0 (List.mem_of_getElem? He0)
    rw [ite_eq_left ⟨Hn0, Hif'⟩]
    wp_apply wp_load_slice_index s2 (sint.Z n) ys (DFrac.own 1) e0 Hn0 $$ [Hs2] as Hs2
    · iframe Hs2; ipureintro; exact He0
    try wp_auto
    wp_if_destruct
    · exfalso; word
    try wp_auto
    have Htier := grpc.internal.mem.shl_pow e0 He62
    wp_apply Hf $$ [] as %pv #Hpv
    · ipureintro; rw [Htier]; exact Int.le_of_lt (Int.pow_pos (by decide))
    try wp_auto
    wp_apply (wp_slice_literal (V := GoInterface) (l := [pv])); isplitr; (· ipureintro; rfl)
    iintro %lp ⟨Lp, -⟩
    try wp_auto
    wp_apply wp_slice_append pl' ps _ [pv] (DFrac.own 1) $$ [Hpl Hplc Lp] as %pl2 ⟨Hpl, Hplc, -⟩
    · iframe Hpl Hplc Lp
    try wp_auto
    ihave %Ha1l := ownSlice_len _ _ _ $$ Ha1
    ihave %Ha2l := ownSlice_len _ _ _ $$ Ha2
    have hix : 0 ≤ sint.Z (W64 (uint.Z e0)) ∧ sint.Z (W64 (uint.Z e0)) < sint.Z a1.len := ⟨by word, by word⟩
    have hix2 : 0 ≤ sint.Z (W64 (uint.Z e0)) ∧ sint.Z (W64 (uint.Z e0)) < sint.Z a2.len := ⟨by word, by word⟩
    wp_apply grpc.internal.mem.max.wp_proofInt as %m %Hm
    try wp_auto
    rw [ite_eq_left hix]
    wp_apply wp_store_slice_index a1 (sint.Z (W64 (uint.Z e0))) t1 n $$ [Ha1] as Ha1
    · iframe Ha1; ipureintro; exact ⟨hix.1, by word⟩
    try wp_auto
    rw [ite_eq_left hix2]
    wp_apply wp_store_slice_index a2 (sint.Z (W64 (uint.Z e0))) t2 n $$ [Ha2] as Ha2
    · iframe Ha2; ipureintro; exact ⟨hix2.1, by word⟩
    try wp_auto
    wp_for_post
    iframe
    iexists (n + W64 1), _, _, pl2, _, e0, n, m, ts ++ [2 ^ uint.nat e0]
    iframe
    isplitl []
    · iapply grpc.internal.mem.isTier_snoc ps ts pv _ Hpsl
      rw [← Htier]
      iframe #
    ipureintro
    have hx : (sint.Z (W64 (uint.Z e0))).toNat = uint.nat e0 := by word
    rw [hx]
    refine ⟨⟨by word, by word, by rw [List.length_set]; exact Ht1, by rw [List.length_set]; exact Ht2⟩,
      grpc.internal.mem.tieredLoopInv_step t1 t2 ts (uint.nat e0) n HLI (by word) (by omega),
      by simp [Hpsl], ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton]; push_cast; rw [Htsl]; word
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact Int.le_trans (Hmax t ht) Hm.2.1
      · simp at ht; subst ht; rw [← Htier]; exact Hm.2.2
    · rcases Hm.1 with h | h
      · subst h
        rcases Hmt with h0 | h0
        · left; exact h0
        · right; exact List.mem_append_left _ h0
      · subst h; right; rw [Htier]; simp
    · omega
    · rcases Hm.1 with h | h
      · subst h; exact Hmt62
      · subst h; rw [Htier]; exact grpc.internal.mem.pow2_mono (by word)
  · -- after the loop: fill the gaps of the tables
    obtain ⟨Hn0, Hnl, Ht1, Ht2⟩ := Hn
    obtain ⟨HLI, Hpsl, Htsl, Hmax, Hmt, Hmt0, Hmt62⟩ := Hinv
    have HF0 := grpc.internal.mem.fillInv_init t1 t2 ts HLI
    have Hp2 := HLI.2.2.1
    ihave IHa : iprop(∃ (j : w64) (u1 : List w64), "i" ∷ i_ptr ↦ j ∗ "Ha1" ∷ a1 ↦* u1 ∗
        "%Hj" ∷ ⌜u1.length = 63 ∧ -1 ≤ sint.Z j ∧ sint.Z j ≤ 61 ∧
          grpc.internal.mem.fillInv u1 ts (sint.Z j)⌝) $$ [i Ha1]
    · iexists _, t1; iframe; ipureintro
      have h61 : ∀ x : w64, sint.Z x = 61 → grpc.internal.mem.fillInv t1 ts (sint.Z x) :=
        fun x hx => hx ▸ HF0
      exact ⟨Ht1, by decide, by decide, h61 _ rfl⟩
    wp_for IHa
    wp_if_destruct
    · obtain ⟨Hu1, Hj0, Hj61, HF⟩ := Hj
      have Hif' : sint.Z j ≥ sint.Z (W64 0) := by simpa using Hif
      ihave %Ha1l := ownSlice_len _ _ _ $$ Ha1
      have hb : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z a1.len := ⟨by word, by word⟩
      have hb1 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) < sint.Z a1.len := ⟨by word, by word⟩
      obtain ⟨y, Hy⟩ : ∃ y, u1[(sint.Z j).toNat]? = some y := ⟨_, List.getElem?_eq_getElem (by word)⟩
      obtain ⟨y1, Hy1⟩ : ∃ y, u1[(sint.Z (j + W64 1)).toNat]? = some y :=
        ⟨_, List.getElem?_eq_getElem (by word)⟩
      try wp_auto
      rw [ite_eq_left hb]
      wp_apply wp_load_slice_index a1 (sint.Z j) u1 (DFrac.own 1) y hb.1 $$ [Ha1] as Ha1
      · iframe Ha1; ipureintro; exact Hy
      try wp_auto
      wp_if_destruct
      · try wp_auto
        rw [ite_eq_left hb1]
        wp_apply wp_load_slice_index a1 (sint.Z (j + W64 1)) u1 (DFrac.own 1) y1 hb1.1 $$ [Ha1] as Ha1
        · iframe Ha1; ipureintro; exact Hy1
        try wp_auto
        rw [ite_eq_left hb]
        wp_apply wp_store_slice_index a1 (sint.Z j) u1 y1 $$ [Ha1] as Ha1
        · iframe Ha1; ipureintro; exact ⟨hb.1, by word⟩
        try wp_auto
        wp_for_post
        iframe
        iexists (j - W64 1), _
        iframe
        ipureintro
        have hjn : (sint.Z (j + W64 1)).toNat = (sint.Z j).toNat + 1 := by word
        have hyD : u1.getD ((sint.Z j).toNat + 1) 0 = y1 := by
          rw [← hjn, List.getD_eq_getElem?_getD, Hy1]; rfl
        have hyj : sint.Z (u1.getD (sint.Z j).toNat 0) = -1 := by
          rw [List.getD_eq_getElem?_getD, Hy]; simp only [Option.getD_some]; word
        have := grpc.internal.mem.fillInv_set u1 ts (sint.Z j) Hp2 HF (by word) (by word) hyj
        rw [hyD, show sint.Z j - 1 = sint.Z (j - W64 1) by word] at this
        exact ⟨by rw [List.length_set]; exact Hu1, by word, by word, this⟩
      · wp_for_post
        iframe
        iexists (j - W64 1), u1
        iframe
        ipureintro
        have hyj : sint.Z (u1.getD (sint.Z j).toNat 0) ≠ -1 := by
          rw [List.getD_eq_getElem?_getD, Hy]; simp only [Option.getD_some]
          intro h; apply Hif; word
        have := grpc.internal.mem.fillInv_keep u1 ts (sint.Z j) HF (by word) (by word) hyj
        rw [show sint.Z j - 1 = sint.Z (j - W64 1) by word] at this
        exact ⟨Hu1, by word, by word, this⟩
    · obtain ⟨Hu1, Hj0, Hj61, HF⟩ := Hj
      have h0 : ¬ sint.Z j ≥ sint.Z (W64 0) := by simpa using Hif
      have Hjm1 : sint.Z j = -1 := by have : sint.Z (W64 0) = 0 := rfl; omega
      rw [Hjm1] at HF
      have HG2 := HLI.2.2.2.2
      ihave IHb : iprop(∃ (j : w64) (u2 : List w64), "i" ∷ i_ptr ↦ j ∗ "Ha2" ∷ a2 ↦* u2 ∗
          "%Hj" ∷ ⌜u2.length = 63 ∧ 1 ≤ sint.Z j ∧ sint.Z j ≤ 63 ∧
            ∀ e < 63, sint.Z (u2.getD e 0) = -1 ∨
              (0 ≤ sint.Z (u2.getD e 0) ∧ sint.Z (u2.getD e 0) < (ts.length : Int))⌝) $$ [i Ha2]
      · iexists _, t2; iframe; ipureintro; exact ⟨Ht2, by decide, by decide, HG2⟩
      wp_for IHb
      wp_if_destruct
      · obtain ⟨Hu2, Hj1, Hj63, HG⟩ := Hj
        have Hif' : sint.Z j ≤ sint.Z (W64 62) := by simpa using Hif
        ihave %Ha2l := ownSlice_len _ _ _ $$ Ha2
        have hb : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z a2.len := ⟨by word, by word⟩
        have hb1 : 0 ≤ sint.Z (j - W64 1) ∧ sint.Z (j - W64 1) < sint.Z a2.len := ⟨by word, by word⟩
        obtain ⟨y, Hy⟩ : ∃ y, u2[(sint.Z j).toNat]? = some y := ⟨_, List.getElem?_eq_getElem (by word)⟩
        obtain ⟨y1, Hy1⟩ : ∃ y, u2[(sint.Z (j - W64 1)).toNat]? = some y :=
          ⟨_, List.getElem?_eq_getElem (by word)⟩
        try wp_auto
        rw [ite_eq_left hb]
        wp_apply wp_load_slice_index a2 (sint.Z j) u2 (DFrac.own 1) y hb.1 $$ [Ha2] as Ha2
        · iframe Ha2; ipureintro; exact Hy
        try wp_auto
        wp_if_destruct
        · try wp_auto
          rw [ite_eq_left hb1]
          wp_apply wp_load_slice_index a2 (sint.Z (j - W64 1)) u2 (DFrac.own 1) y1 hb1.1 $$ [Ha2] as Ha2
          · iframe Ha2; ipureintro; exact Hy1
          try wp_auto
          rw [ite_eq_left hb]
          wp_apply wp_store_slice_index a2 (sint.Z j) u2 y1 $$ [Ha2] as Ha2
          · iframe Ha2; ipureintro; exact ⟨hb.1, by word⟩
          try wp_auto
          wp_for_post
          iframe
          iexists (j + W64 1), _
          iframe
          ipureintro
          have hjn : (sint.Z (j - W64 1)).toNat = (sint.Z j).toNat - 1 := by word
          have hyD : u2.getD ((sint.Z j).toNat - 1) 0 = y1 := by
            rw [← hjn, List.getD_eq_getElem?_getD, Hy1]; rfl
          have := grpc.internal.mem.fill2_set u2 ts.length (sint.Z j).toNat (by word) (by word) HG
          rw [hyD] at this
          exact ⟨by rw [List.length_set]; exact Hu2, by word, by word, this⟩
        · wp_for_post
          iframe
          iexists (j + W64 1), u2
          iframe
          ipureintro; exact ⟨Hu2, by word, by word, HG⟩
      · -- `return &BinaryTieredBufferPool{...}, nil`
        obtain ⟨Hu2, Hj1, Hj63, HG⟩ := Hj
        try wp_auto
        ipersist «$r0»
        ipersist Ha1
        ipersist Ha2
        ipersist Hpl
        imodintro
        iapply HΦ
        unfold grpc.internal.mem.isBinaryTiered
        imodintro
        iexists a1, a2, pl', fb, mt, u1, u2, ps, ts
        iframe #
        ipureintro
        refine ⟨Hpsl, Hu1, Hu2, fun e he => ?_, HG, Hmax, Hmt, Hmt0, Hmt62⟩
        rcases HF.2 e he with ⟨ha, hb⟩ | hr
        · left; exact ⟨ha, by rw [if_pos (by omega)] at hb; exact hb⟩
        · right; exact hr

end proof

end EtcdGrove
end Perennial

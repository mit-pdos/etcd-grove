/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfChangeSingle__PbModelSize.lean`: cached, the size cache is
loaded from the change's `protobuf` invariant (`pbMsg`; the caller's witness's invariant if it holds one,
whose flag says the cache is `cacheStore` of the size) and, if above 0, returned less one; otherwise each
set field adds its tag (one byte) and value (`pbcodec.SizeVarint`), then the unknown fields' length
(frozen beside the invariant, a non-atomic load): `ccsSize`, field by field; the cache is stored into the
invariant (`pbCacheSt_store`: the fields at `dq` agree with the flag's carrier, `ccsFieldsAt_agree`; frozen,
they are one and the flag is set, `ccsFieldsAt_cells`). As `Entry`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeSingle__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 1000000 in
theorem raftpb.ConfChangeSingle.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    raftpb.ConfChangeSingle.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l dq c cached fr
  wp_start as ⟨Hm, Hfr⟩
  iunfold ccsPtsC at Hm
  icases Hm with ⟨%pt, %pn, %Hl, HT, #HTc, HN, #HNc, #Hpb⟩
  -- the invariant this call uses: the caller's witness's, if it holds one, else the change's own
  iunfold ccsFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt raftpb.ConfChangeSingle l c.uf (ccsSize c) fr $$ Hpb Hfr
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨-, ⟨%us, #HU, #HUs⟩, %Huf⟩
  iunfold pbCacheInv at Hinv
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt raftpb.ConfChangeSingle l c.uf γ sc o (ccsSize c) fr $$ Ho Hset
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  inext
  iexists sc
  iframe Hsc
  iintro Hsc
  imod Hclose2 with -
  imod Hclose $$ [Hst Hsc Ho] with -
  · inext; iexists st, sc, o; iframe
  imodintro
  wp_auto
  wp_if_destruct
  · iapply HΦ
    isplitl
    · iapply (ccsPtsC_fold l dq c pt pn Hl) $$ HT HTc HN HNc Hpb
    isplitr
    · ipureintro
      intro h hsz
      have hfr : fr = true := by
        rcases h with h | h
        · cases h
        · exact h
      obtain ⟨hsc, -⟩ := Hfsc hfr
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %h; cases h.1
  -- the size, field by field (both the uncached call and a cached one whose cache is 0)
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | y, _ | k, u⟩
  all_goals simp only at Huf ⊢
  all_goals ihave #HTc' := HTc
  all_goals ihave #HNc' := HNc
  all_goals (try (iunfold optCell at HTc'; simp only))
  all_goals (try (iunfold optCell at HNc'; simp only))
  all_goals first
    | (icases HTc' with %Hpy; subst Hpy; wp_auto)
    | (ihave %Hpy := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpy, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals first
    | (icases HNc' with %Hpn; subst Hpn; wp_auto)
    | (ihave %Hpn := typedPointsto_not_null pn _ _ $$ HNc'
       simp only [decide_eq_false Hpn, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals ihave %Hul := ownSlice_len _ _ _ $$ HUs
  -- the cache stored (into the invariant, which keeps the flag's claim), the size returned
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    -- the size computed: `ccsSize`, field by field, when it fits an `int`
    have key : ccsSize rc < 2 ^ 63 → sint.Z M = ccsSize rc := by
      intro hsz
      subst hM hrc
      try clear Hif
      have e : ∀ x : w64, (uint.Z x).toNat = uint.nat x := fun _ => rfl
      simp only [ccsSize, optVarintSize, Option.map, e, ← enumNat_eq] at hsz ⊢
      rw [models_lab.pbcodec.w64OfNat us.len u.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
      try generalize varintSize (uint.nat (W64 (sint.Z y))) = A at hsz ⊢
      try generalize varintSize (uint.nat k) = C at hsz ⊢
      simp only [W64, ← BitVec.ofInt_add]
      rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
      omega
    subst hrc
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    try (exact CoPset.subseteq_top)
    icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    ihave HR := ccsFieldsAt_mk l dq _ _ _ _ $$ HT HTc HN HNc
    imod pbCacheSt_store raftpb.ConfChangeSingle l _ γ sc' o' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz))
        _ (ccsFieldsAt_agree l dq _ _ _ _ _) (dq = DFrac.discard)
        (fun h => by subst h; exact ccsFieldsAt_cells l _ _ _ _ _) $$ Ho HR with ⟨⟨%o'', Ho⟩, HR, Hrf⟩
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, o''; iframe
    imodintro
    wp_auto
    iunfold ccsFieldsAt at HR
    icases HR with ⟨HT, -, HN, -⟩
    iapply HΦ
    isplitl [HT HN]
    · iapply (ccsPtsC_fold l dq ⟨_, _, _⟩ _ _ Hl) $$ HT HTc HN HNc Hpb
    isplitr
    · ipureintro
      intro _ hsz
      exact key hsz
    · iintro %Hc
      unfold ccsFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact ⟨Hc.2.1, Hc.2.2⟩

end proof

end EtcdGrove
end Perennial

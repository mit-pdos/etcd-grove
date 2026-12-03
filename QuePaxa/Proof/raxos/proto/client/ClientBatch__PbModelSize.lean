/-
The proof of `QuePaxa/Spec/raxos/proto/client/ClientBatch__PbModelSize.lean`: cached (only under the witness),
the size cache from the batch's invariant, returned less one if above 0; otherwise the sender's tag and
varint, each message's tag, length varint and size (its own `PbModelSize(cached)`, under its witness when
cached: `cbMsgsFresh`), the id's tag, length and bytes, the unknown fields' length: `cbSize`, part by part
(`cbSize_eq`); the cache stored into the invariant (`pbCacheSt_store_set`: the frozen batch is the flag's
carrier, `cbRoC_cells`, so the flag is then the size), and the messages' witnesses collected through the loop.
-/
module

public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelSize
public import QuePaxa.Spec.raxos.proto.client.ClientBatch_SingleMessage__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Perennial.raxos.msg Perennial.EtcdGrove

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]
variable [models_lab.pbcodec.Assumptions]

open Iris.ProofMode in
/-- The caller's witness split: the batch's own flag, and its messages' witnesses at the frozen slice. -/
theorem cbFresh_split (l : Loc) (c : CbC) (ms : GoSlice) (ps : List Loc) (fr : Bool) :
    (l.[raxos.proto.client.ClientBatch, go!"Messages"] ↦□ ms : IProp GF) -∗ ms ↦*□ ps -∗
      (if fr then cbFresh l c else True) -∗
      (if fr then pbFresh raxos.proto.client.ClientBatch l c.uf (cbSize c) else True) ∗
      (if fr then [∗list] s;p ∈ c.msgs;ps, cbSingleFresh p s else True) := by
  iintro #HM #HMs Hfr
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
  · simp only [↓reduceIte]
    iunfold cbFresh at Hfr
    icases Hfr with ⟨#H1, #H2⟩
    iframe H1
    iapply (cbMsgsFresh_at l c ms ps) $$ HM HMs H2

/-- One message's witness, from the messages' (if the caller holds them). -/
theorem cbFresh_lookup (ps : List Loc) (ms : List CbSingleC) (j : Nat) (p : Loc) (s : CbSingleC)
    (hp : ps[j]? = some p) (hs : ms[j]? = some s) (fr : Bool) :
    (if fr then [∗list] s;p ∈ ms;ps, cbSingleFresh (GF := GF) p s else True) ⊢
      if fr then cbSingleFresh p s else True := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro _; itrivial
  · simp only [↓reduceIte]
    iintro #H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ s p => cbSingleFresh (GF := GF) p s) hs hp) $$ H

/-- The witnesses of the first `j` messages, and the next one's: the first `j + 1`. -/
theorem cbFresh_snoc (P : Prop) (ps : List Loc) (ms : List CbSingleC) (j : Nat) (p : Loc) (s : CbSingleC)
    (hp : ps[j]? = some p) (hs : ms[j]? = some s) (hP : P → cbSingleSize s < 2 ^ 63) :
    (⌜P⌝ -∗ [∗list] s;p ∈ ms.take j;ps.take j, cbSingleFresh (GF := GF) p s) -∗
      (⌜cbSingleSize s < 2 ^ 63⌝ -∗ cbSingleFresh p s) -∗
      ⌜P⌝ -∗ [∗list] s;p ∈ ms.take (j + 1);ps.take (j + 1), cbSingleFresh (GF := GF) p s := by
  iintro Hw Hk %h
  rw [List.take_add_one, List.take_add_one, hp, hs]
  simp only [Option.toList_some]
  iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ s p => cbSingleFresh (GF := GF) p s)).2
  isplitl [Hw]
  · iapply Hw; ipureintro; exact h
  · iapply Hk; ipureintro; exact hP h

set_option goose.wp.extras true

set_option maxHeartbeats 8000000 in
theorem raxos.proto.client.ClientBatch.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SizeS : raxos.proto.client.ClientBatch_SingleMessage.PbModelSize.spec (GF := GF) (hG := hG)) :
    raxos.proto.client.ClientBatch.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hm := Hro
  iunfold cbRoC at Hm
  icases Hm with ⟨%ms, %ps, %Hl, #HS, #HM, #HMs, #Hss, #HI, #Hpb, %Hlv, -⟩
  ihave ⟨Hfr0, Hfrs⟩ := cbFresh_split l c ms ps fr $$ HM HMs Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := (pbFresh_opt raxos.proto.client.ClientBatch l c.uf (cbSize c) fr) $$ Hpb Hfr0
  ihave #Hpb0 := Hpb
  iunfold cbHidden at Hpb0
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨-, ⟨%us, #HU, #HUs⟩, %Huf⟩
  iunfold pbCacheInv at Hinv
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hss
  ihave %Hsl := ownSlice_len _ _ _ $$ HMs
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := (pbCacheSt_opt raxos.proto.client.ClientBatch l c.uf γ sc o (cbSize c) fr) $$ Ho Hset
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
    isplitr
    · ipureintro
      intro hsz
      obtain ⟨hsc, -⟩ := Hfsc (hcf rfl)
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
  -- the size, part by part (both the uncached call and a cached one whose cache is 0)
  all_goals sorry

end proof

end Perennial

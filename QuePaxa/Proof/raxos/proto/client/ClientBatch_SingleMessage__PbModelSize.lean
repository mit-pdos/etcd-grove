/-
The proof of `QuePaxa/Spec/raxos/proto/client/ClientBatch_SingleMessage__PbModelSize.lean`: cached, the size
cache is loaded from the message's `protobuf` invariant (`pbMsg`; the caller's witness's, whose flag says the
cache is `cacheStore` of the size) and, if above 0, returned less one; otherwise the string adds its tag, its
length's varint and its bytes, then the unknown fields' length (frozen beside the invariant): `cbSingleSize`;
the cache is stored into the invariant (`pbCacheSt_store_set`: the frozen fields are the flag's carrier, so the
flag is then the size). As `ConfChangeSingle`'s.
-/
module

public import QuePaxa.Spec.raxos.proto.client.ClientBatch_SingleMessage__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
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

set_option goose.wp.extras true

set_option maxHeartbeats 1000000 in
theorem raxos.proto.client.ClientBatch_SingleMessage.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    raxos.proto.client.ClientBatch_SingleMessage.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro p s cached fr hcf
  wp_start as ⟨Hm, Hfr⟩
  iunfold cbSingleRoC at Hm
  icases Hm with ⟨%Hl, #HM, #Hpb⟩
  iunfold cbSingleFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := (pbFresh_opt raxos.proto.client.ClientBatch_SingleMessage p s.uf (cbSingleSize s) fr) $$ Hpb Hfr
  ihave #Hpb0 := Hpb
  iunfold cbSingleHidden at Hpb0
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
  ihave ⟨Ho, %Hfsc⟩ := (pbCacheSt_opt raxos.proto.client.ClientBatch_SingleMessage p s.uf γ sc o (cbSingleSize s) fr) $$ Ho Hset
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
  -- the size, field by field (both the uncached call and a cached one whose cache is 0)
  all_goals sorry

end proof

end Perennial

/-
**A `TxnResponse` whose header is lent** (#81 s8r2, W-b, 2026-12-05; coordinator-E #81 7430111726): as
`PbReplyLent.lean`'s replies, the top-level transaction reply the apply thread builds and the gRPC layer
fills later (`header.fill`). `txnRespLent` is `txnRespRoC` with its header lent (`optHdrLent`) instead of
frozen, its elements frozen (`respOpsRoC`: the nested replies' headers are never filled, they are frozen at
allocation); `txnRespLent_cells`: the level's frozen cells, if any, agree with it, so they have its size
(`pbCacheSt_store_lent`'s premise).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderLent
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `TxnResponse`'s pointer and scalar fields and its elements frozen, its header lent. -/
def txnRespSubsLent (l : Loc) (dqI dqR : DFrac) (t : TxnRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (s3 : GoSlice) (ps3 : List Loc),
    l.[etcdserverpb.TxnResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦□ t.succeeded ∗
    l.[etcdserverpb.TxnResponse, go!"Responses"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗
    optHdrLent ph dqI dqR t.header ∗ respOpsRoC ps3 t.responses)

/-- **A `*TxnResponse` holding `t`, its header lent.** -/
def txnRespLent (l : Loc) (dqI dqR : DFrac) (t : TxnRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ txnRespSubsLent l dqI dqR t ∗ pbMsg etcdserverpb.TxnResponse l t.uf ∗
    ⌜ufWire txnRespSchema t.uf⌝)

open Iris.ProofMode in
theorem txnRespLent_cells (l : Loc) (dqI dqR : DFrac) (t : TxnRespC) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.TxnResponse l t.uf n ⊢
      txnRespLent l dqI dqR t -∗ txnRespLent l dqI dqR t ∗ ⌜n = txnRespSize t⌝ := by
  rw [pbCells_txnResp]
  unfold txnRespCells txnRespLent txnRespSubsLent
  iintro ⟨%t', ⟨%ph', %s3', %ps3', #HH', #Hh', #HS', #HR', #HL', #Hk'⟩, %ht'⟩
    ⟨%Hl, ⟨%ph, %s3, %ps3, #HH, #HS, #HR, #HL, Hh, #Hk⟩, #Hpb, %Huf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH' HH
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HR' HR
  subst e1 e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HL' HL
  subst e3
  ihave %eS := typedPointsto_agree_wand _ _ _ _ _ $$ HS' HS
  ihave #Hkf := respOpsRoC_fz _ _ $$ Hk
  ihave %eK := respOpsFz_agree _ _ _ $$ Hk' Hkf
  ihave ⟨Hh, %eh⟩ := optHdrLent_agree _ dqI dqR _ _ $$ Hh' Hh
  isplitl
  · isplitr
    · ipureintro; exact Hl
    isplitl
    · iexists _, _, _
      iframe HH HS HR HL Hh Hk
    isplitr
    · iexact Hpb
    · ipureintro; exact Huf
  ipureintro
  rw [← ht'.2, txnRespSize_eq, txnRespSize_eq, eS, eK, eh, ht'.1]

end defs

end EtcdPb

end EtcdGrove
end Perennial

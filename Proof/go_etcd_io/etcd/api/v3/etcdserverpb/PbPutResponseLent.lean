/-
**A `*PutResponse` whose header is lent** (#81 s8r, W-b, 2026-12-05; coordinator-E #81 7430111726):
what the server holds of a put's reply between the apply thread and the gRPC layer's `header.fill`:
the reply's level frozen (its pointer fields `↦□`, `pbMsg`), its `PrevKv` frozen (`kvRoC`), its header
lent (`hdrLent`: the ids still to be filled). `proto.Size` of it walks it
(`PutResponse.PbModelSize.specHdrLent`), storing the reply's size cache without setting its flag (the
header it would freeze is not frozen: `putRespLent_cells`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderLent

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

/-- **A `*PutResponse` holding `c`, its header lent** (see the file header). -/
def putRespLent (l : Loc) (dqI dqR : DFrac) (c : PutRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ (∃ ph pk : Loc, l.[etcdserverpb.PutResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.PutResponse, go!"PrevKv"] ↦□ pk ∗ optHdrLent ph dqI dqR c.header ∗
      optKv pk c.prevKv) ∗
    pbMsg etcdserverpb.PutResponse l c.uf ∗ ⌜ufWire putRespSchema c.uf⌝)

open Iris.ProofMode in
/-- **The reply's frozen cells have its size** (`pbCacheSt_store_lent`'s premise): they agree with the
lent reply on its pointers, its `PrevKv` and its header. -/
theorem putRespLent_cells (l : Loc) (dqI dqR : DFrac) (c : PutRespC) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.PutResponse l c.uf n ⊢
      putRespLent l dqI dqR c -∗ putRespLent l dqI dqR c ∗ ⌜n = putRespSize c⌝ := by
  rw [pbCells_putResp]
  unfold putRespCells putRespLent
  iintro ⟨%c', ⟨%ph', %pk', #HH', #HP', #Hh', #Hk'⟩, %hc'⟩
    ⟨%Hl, ⟨%ph, %pk, #HH, #HP, Hh, #Hk⟩, #Hpb, %Huf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 e2
  ihave #Hkf := optKv_fz _ _ $$ Hk
  ihave %ek := optKvFz_agree _ _ _ $$ Hk' Hkf
  ihave ⟨Hh, %eh⟩ := optHdrLent_agree _ dqI dqR _ _ $$ Hh' Hh
  isplitl
  · isplitr
    · ipureintro; exact Hl
    isplitl
    · iexists ph, pk
      iframe HH HP Hh Hk
    isplitr
    · iexact Hpb
    · ipureintro; exact Huf
  ipureintro
  rw [← hc'.2]
  unfold putRespSize
  rw [ek, eh, hc'.1]

end defs

end EtcdPb

end EtcdGrove
end Perennial

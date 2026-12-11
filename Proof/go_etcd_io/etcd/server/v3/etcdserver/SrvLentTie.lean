/- Lean-first (no Rocq counterpart).

**The `hL` tie of a lent start's mode to the member's data store** (d4-hSC lentstart, 2026-12-11; #92, the tie
approved by the d4-hSC lead): `SrvLent.Tie L`, the member's guarantee `L.Mem` at the server `s`, its read names `γr`,
member id `nid` and raft's restart commit `c0` gives a data store `S` with `SrvLentAt L.Tk L.Rm s γr nid c0 S`
(`SnapLiveDefs.lean`: the ticket `srvLiveTkS s S c0`, the removal facts the store's `dataRmG S.c S.g`, the snapshot
location, the image certificate and the index reader). It is what the proofs of `applyAll.specSnapM (some L)` and
`applyAll.specBatch (some L)` take of `L`, and what the lent `Start`'s user (`NewServer`'s lent arm) discharges.
Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyAllSnapCrashDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The tie** (see the file header): wherever the member's guarantee holds, the mode's ticket and removal facts are a
data store's, whose client's certificate law holds at the apply protocol's lock (`srvLentIC.law`, aasnap's row (a);
`applyAll.wp_proofSnapCrash`'s `hLA`). -/
def SrvLent.Tie (L : SrvLent GF) : Prop :=
  ∀ (s : Loc) (γr : ReadNames) (nid : w64) (c0 : Nat), L.Mem s γr nid c0 →
    ∃ S : SrvData GF, SrvLentAt L.Tk L.Rm s γr nid c0 S ∧ srvLentIC.law S γr.raft.raft.cl

/-- **The canonical lent mode of a data store's member**: the guarantee is the tie itself at some store, so
`SrvLent.Tie` holds by construction (`srvLentOf_tie`), for any directory row `RD` and at the removal facts and ticket
of the store `S` the start lends. -/
def srvLentOf (RD : IProp GF) (S : SrvData GF) (c0 : Nat) (s : Loc) : SrvLent GF where
  RD := RD
  Tk := srvLiveTkS s S c0
  Mem := fun s' γr nid c0' => s' = s ∧ c0' = c0 ∧ SrvLentAt (srvLiveTkS s S c0) (dataRmG S.c S.g) s γr nid c0 S ∧
    srvLentIC.law S γr.raft.raft.cl
  Rm := dataRmG S.c S.g
  Sv := dbIdxLb S.c.γix
  Bk := fun γB i => iprop(∃ (o : DataO) (gout : GName), backend.bModeGout γB gout ∗
    savedPredOwn gout DFrac.discard (dataOutw o S.cl.Out) ∗ dataCurOwn S.g o)

theorem srvLentOf_tie (RD : IProp GF) (S : SrvData GF) (c0 : Nat) (s : Loc) :
    SrvLent.Tie (srvLentOf RD S c0 s) := by
  rintro s' γr nid c0' ⟨rfl, rfl, h, hic⟩
  exact ⟨S, h, hic⟩

/-- **The member's ticket is monotone in the applied index** (`srvLiveTk`'s ceiling bound `x0 ≤ max c0 ai` weakens with
`ai`; the other rows do not name it). -/
theorem srvLiveTkS_mono (s : Loc) (S : SrvData GF) (c0 : Nat) (i J : Fs.Ino) (a a' : w64)
    (h : uint.Z a ≤ uint.Z a') :
    srvLiveTkS (GF := GF) s S c0 i J a ⊢ srvLiveTkS s S c0 i J a' := by
  unfold srvLiveTkS srvLiveTk
  iintro ⟨Hdd, ⟨%Hr, Hst, Hb, Hwb, Hro, Ha, Hv, ⟨%x0, Ht, %hx0⟩, Hsd, Hstep, Hsync⟩, Himg⟩
  iframe Hdd Hst Hb Hwb Hro Ha Hv Hsd Hstep Hsync Himg
  isplitr
  · ipureintro; exact Hr
  iexists x0
  iframe Ht
  ipureintro
  have : uint.nat a ≤ uint.nat a' := by word
  omega

/-- The canonical lent mode's ticket is monotone (`SrvLent.TkMono`, what `applyAll.wp_proofBatch (some L)` takes). -/
theorem srvLentOf_tkMono (RD : IProp GF) (S : SrvData GF) (c0 : Nat) (s : Loc) :
    (srvLentOf RD S c0 s).TkMono := by
  intro i J a a' h
  exact srvLiveTkS_mono s S c0 i J a a' h

end defs

end EtcdGrove
end Perennial

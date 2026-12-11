/- Lean-first (no Rocq counterpart).

**The start mode of P10** (d4-hSC, 2026-12-11; #92 7608759900): `Option (SrvLent GF)`, `none` at a plain start and
`some L` at a lent (crash-mode) first start, `L` holding what code keeps of a lent start that the plain rows do not
name: the stop image's directory row `L.RD`, the snapshot install's ticket `L.Tk i J ai` (at the current backend's
inode `i`, the directory `J` of code's share of its path and the applied index `ai`), and what the member guarantees of
them, `L.Mem` (a `Prop`: the data store's vocabulary sits above `applyAll`'s spec in the import graph). Shared by piece 1 (`SnapOwnL.lean`:
the rows at the mode, `srvSnapResL`/`srvSnapOwnL` here) and piece 2 (`applySnapshot.specSnapM`/`applyAll.specSnapM` at the mode; the member's ticket
`srvLiveTkS`, `SnapLiveDefs.lean`). Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLentDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapROL

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section mode
variable [GooseExts] [GooseSemantics] [GooseInterp]

/-- **What code keeps at a lent first start beyond the plain rows** (see the file header). -/
structure SrvLent (GF : BundledGFunctors) where
  RD : IProp GF
  Tk : Fs.Ino → Fs.Ino → w64 → IProp GF
  /-- What the member guarantees of the mode at the server `s`, its read names, member id and raft's restart commit
  (`applyAll.specSnapM (some L)`'s premise; at the member, its data store: `SrvLentAt`, `SnapLiveDefs.lean`). -/
  Mem : Loc → ReadNames → w64 → Nat → Prop
  /-- The snapshot directory's removal facts (`srvSnapROL`'s `Rm`; at the member the data store's `dataRmG`, P17). -/
  Rm : w64 → IProp GF
  /-- (P15 (b) (D), E #92 7616738695) What the floor raise at the durable commit gives beyond the removal facts, at the applied index (at
  the member the store's `dbIdxLb S.c.γix`, the lent `SaveSnap`'s). -/
  Sv : w64 → IProp GF
  /-- (P15 (b) (C), E #92 7617223469) **The current backend `γB` at the inode `i` is the mode's current open** (not
  persistent): at the member the store's open `o` with the backend mode's saved output `dataOutw o S.cl.Out` and code's
  half of the current open's name (`dataCurOwn S.g o`, γco correction #92 7617365909/7617378841), what the store's floor raise at the snapshot's durable commit
  takes with `bSynced` (`dataFloorDur.law`). -/
  Bk : backend.BNames → Fs.Ino → IProp GF

/-- The ticket is monotone in the applied index (what `srvSnapOwnL_mono` needs at a lent start). -/
def SrvLent.TkMono {GF : BundledGFunctors} (L : SrvLent GF) : Prop :=
  ∀ (i J : Fs.Ino) (a a' : w64), uint.Z a ≤ uint.Z a' → L.Tk i J a ⊢ L.Tk i J a'

/-- `SrvLent.TkMono` at the mode (trivial at `none`). -/
def SrvLent.monoOpt {GF : BundledGFunctors} :
    Option (SrvLent GF) → Prop
  | none => True
  | some L => L.TkMono

end mode

section snap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-- **`srvSnapRes` at the start mode and the applied index `ai`**: today's at `none` (`srvSnapResL_none`, `ai` unused);
at a lent start `srvSnapResM (some i)`'s rows at the current backend's inode `i`, the directory `J` of code's share of
the path exposed, the ticket `L.Tk i J ai`, and (P15 (b) (C)) the backend as the mode's current open, `L.Bk d.γB i`. -/
def srvSnapResL (lent : Option (SrvLent GF)) (s : Loc) (E : apply.AEnv GF) (γA : ApplyNames) (cl : Cluster)
    (ai : w64) : IProp GF :=
  match lent with
  | none => srvSnapRes s E γA cl
  | some L => iprop(∃ (i J : Fs.Ino) (d : mvcc.KBReal) (al : Loc) (dd : GoString),
      ⌜E.BkTie = srvBkTie d⌝ ∗
      srvStopChansM (some i) cl γA d ∗ backend.bOpen d.γB (srvOpenQ E.authMode) ∗
      srvAlarmStoreAddr s ↦□ al ∗
      srvCfgFieldAddr s go!"DataDir" ↦□ dd ∗ backend.bPathQ d.γB.db (config.backendPathOf dd) srvRowShare J ∗
      backend.bFile d.γB (config.backendPathOf dd) ∗ L.Tk i J ai ∗
      L.Bk d.γB i)

theorem srvSnapResL_none (s : Loc) (E : apply.AEnv GF) (γA : ApplyNames) (cl : Cluster) (ai : w64) :
    srvSnapResL (GF := GF) none s E γA cl ai = srvSnapRes s E γA cl := rfl

/-- **`srvSnapOwn` at the start mode** (`srvSnapOwnL_none`): the same rows, the backend's own resources at the mode; at
a lent start the read-only bundle at the mode's removal facts (`srvSnapROL L.Rm`, P17: the data store's directory),
with no server removal counter (the store's `γrm` counts). -/
def srvSnapOwnL (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames)
    (ai : w64) : IProp GF :=
  match lent with
  | none => iprop(∃ (γm : GName) (c : Nat), srvSnapRO s ci E γr γm ∗ ⌜c ≤ uint.nat ai + 1⌝ ∗
      monoNatAuthOwn γm 1 c ∗ srvSnapResL none s E γA γr.raft.raft.cl ai)
  | some L => iprop(srvSnapROL L.Rm s ci E γr ∗ srvSnapResL (some L) s E γA γr.raft.raft.cl ai)

theorem srvSnapOwnL_none (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) (ai : w64) :
    srvSnapOwnL (GF := GF) none s ci E γr γA ai = srvSnapOwn s ci E γr γA ai := rfl

end snap

end EtcdGrove
end Perennial

/- I-L. **The installed writer's selection at the Stage 1 names, as definitions** (moved out of `WriterStageLinked`,
zeldovich-4 for agy-1, codex-1 #92 7688980714): the link and the raw-map predicate chosen on the same `ReadNames`
(`stageLink`, `stagePr`), and at the names a no-lease, no-auth server is built at (`lm = .none`, `au = false`) the
installed writer's (`installedSelection`). A defs module, so the restart consumer and Stop/run can name the selection
without importing the linking modules (`WriterStageLinked`, which proves the selected batch). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentWrite
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLink
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalF

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open etcd_dist.Skel

open Classical in
/-- The link at the read names `γr`: at the Stage 1 names (`stageNames`) the installed writer's (at
`γr.raft.raft.boot.length`, matching both fresh start and restart `bootstrapBackend`), else the server's. -/
def stageLink (γil : GName) (γr : ReadNames) (_k0 : Nat) (lw : GName) : TLink GF :=
  if stageNames γr then writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil
  else srvLink γr.raft.raft lw

open Classical in
/-- The raw-map predicate at the read names `γr`: at the Stage 1 names `srvPr` (at `γr.raft.raft.boot.length`),
else `True`. -/
def stagePr (γr : ReadNames) (_k0 : Nat) (ls : GName) : GMap GoString backend.BktData → IProp GF :=
  if stageNames γr then srvPr γr γr.raft.raft.boot.length ls else fun _ => iprop(True)

open Classical in
/-- I-L (zeldovich-4, D1b item 2). **The raw-map predicate at the read names `γr`, over the writer's**: at the Stage 1
names the writer's `Pw γr ls`, else `True`. `stagePr` is it at `srvPr` (`stagePr_eq_W`); the saved restart's is it at
`srvPrI` (`stagePrI_eq_W`, `WriterStageLinked`). -/
def stagePrW (Pw : ReadNames → GName → GMap GoString backend.BktData → IProp GF)
    (γr : ReadNames) (_k0 : Nat) (ls : GName) : GMap GoString backend.BktData → IProp GF :=
  if stageNames γr then Pw γr ls else fun _ => iprop(True)

/-- `stagePr` is `stagePrW` at `srvPr` (at `γr.raft.raft.boot.length`). -/
theorem stagePr_eq_W :
    stagePr (GF := GF) = stagePrW (fun γr ls => srvPr γr γr.raft.raft.boot.length ls) := rfl

/-- At the names a no-lease, no-auth server is built at, the selection is the installed writer's
(at `γr.raft.raft.boot.length`, independent of `k0`). -/
theorem installedSelection (γil : GName) (γr : ReadNames) (k0 : Nat) (lw ls : GName)
    (hlm : γr.kv.lm = .none) (hau : γr.kv.au = false) :
    stageLink (GF := GF) γil γr k0 lw = writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil ∧
      stagePr (GF := GF) γr k0 ls = srvPr γr γr.raft.raft.boot.length ls := by
  simp only [stageLink, stagePr, ite_eq_left (show stageNames γr from ⟨hlm, hau⟩), and_self]

end defs
end EtcdGrove
end Perennial

/- Lean-first (no Rocq counterpart).

**Case (D)'s data side: the pipeline's states** (#85, F12 (D1), bdD3, 2026-12-10; bdT0: the draft adopted, its
definitions now D1m's in `BootLeft.lean`, F12 (D1) dfix, coordinator-E #84 7594476060): `memberAreasLeft`'s fourth case
has the data side `bootLeft.dataAreaLeftAD a d cl` (`db` absent or a durable database well formed at the member's
cluster, `bootLeft.dbLeftD`, `bootLeft.dbWF`). Here: `bootLeft.dbSideFP_left`, and the states of the (D) data pipeline
(`sFsnD`, `sFx0D`) and of all four cases (`sFsnL`, `sFx0L`, `sFtL`). Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftStates

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

section inst
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- `dbSideFP P` at a `P` below `dbLeft … true` is `dbSideF … true`. -/
theorem bootLeft.dbSideFP_left (P : Fs.Ino → IProp GF) (hP : ∀ i, P i ⊢ dbLeft i true) (sd : GoString) :
    bootLeft.dbSideFP P sd ⊢ bootLeft.dbSideF sd true := by
  unfold bootLeft.dbSideFP bootLeft.dbSideF
  iintro ⟨%R, %dq, %j, %qc, %h, Hi, Hs, Hp, Hc, Hn, Hdb⟩
  iexists R, dq, j, qc, h
  iframe Hi Hs Hp Hc Hn
  icases Hdb with (%hn | ⟨%i, %hi, Hx⟩)
  · ileft; ipureintro; exact hn
  · iright; iexists i
    isplitr
    · ipureintro; exact hi
    iapply hP i $$ Hx

end inst

end defs

section states
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (D) **After `TouchDirAll(MemberDir())`, the snapshot's input** over (D)'s data side (`bootLeft.sFsn`'s). -/
def bootLeft.sFsnD (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has
  bootLeft.dataMemFP (bootLeft.dbLeftD cl) a.R a.r cfg.DataDir'

/-- (D) **After `bootstrapSnapshot`, the backend file's side** over (D)'s data side (`bootLeft.sFx0`'s). -/
def bootLeft.sFx0D (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has
  bootLeft.dbSideFP (bootLeft.dbLeftD cl) (config.snapDirOf cfg.DataDir')

/-- `sFx0D` is `sFx0` at (D), less `dbWF`. -/
theorem bootLeft.sFx0D_left (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF) :
    bootLeft.sFx0D cfg cl a ⊢ bootLeft.sFx0 cfg (a, .tornD) := by
  unfold bootLeft.sFx0D bootLeft.sFx0
  letI := a.ext; letI := a.semOk; letI := a.has
  exact bootLeft.dbSideFP_left _ (bootLeft.dbLeftD_left cl) _

/-- `sFx0D_left`, unfolded. -/
theorem bootLeft.sFx0D_left' (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF) :
    bootLeft.sFx0D cfg cl a ⊢ (letI := a.ext; letI := a.semOk; letI := a.has;
      bootLeft.dbSideF (config.snapDirOf cfg.DataDir') true) := by
  unfold bootLeft.sFx0D
  letI := a.ext; letI := a.semOk; letI := a.has
  exact bootLeft.dbSideFP_left _ (bootLeft.dbLeftD_left cl) _

/-- **The snapshot's input in every case**: `sFsn` in (A), (B), (C), `sFsnD` in (D). -/
def bootLeft.sFsnL (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (p : bootLeft.Ix GF) :
    IProp GF :=
  match p.2 with
  | .fresh => bootLeft.sFsn cfg p
  | .blank => bootLeft.sFsn cfg p
  | .unnamed => bootLeft.sFsn cfg p
  | .tornD => bootLeft.sFsnD cfg cl p.1

/-- **The backend file's side in every case**: `sFx0` in (A), (B), (C), `sFx0D` in (D). -/
def bootLeft.sFx0L (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (p : bootLeft.Ix GF) :
    IProp GF :=
  match p.2 with
  | .fresh => bootLeft.sFx0 cfg p
  | .blank => bootLeft.sFx0 cfg p
  | .unnamed => bootLeft.sFx0 cfg p
  | .tornD => bootLeft.sFx0D cfg cl p.1

/-- (case (D)) **After `wal.Exist`'s `true`, and after `Unsaved`'s `(true, nil)`**: the torn area and the backend
file's side over (D)'s data side. -/
def bootLeft.sFtD (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF) : IProp GF :=
  iprop(bootLeft.walTornR cfg a ∗ bootLeft.sFx0D cfg cl a)

/-- **After `wal.Exist`'s `true`, in every case**: `bootLeft.sFt` (a clean blank WAL) in (A), (B), (C), `sFtD` in (D). -/
def bootLeft.sFtL (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (p : bootLeft.Ix GF) :
    IProp GF :=
  match p.2 with
  | .fresh => bootLeft.sFt cfg p
  | .blank => bootLeft.sFt cfg p
  | .unnamed => bootLeft.sFt cfg p
  | .tornD => bootLeft.sFtD cfg cl p.1

end states

end EtcdGrove
end Perennial

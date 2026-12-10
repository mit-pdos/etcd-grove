/- Lean-first (no Rocq counterpart).

**`bootLeft.fs.law` from the callees' specs and three open laws** (#85 route A, 2026-12-10): the bundle of
`BootLeftLaws.lean` instantiated at the indexed states of `BootLeftStates.lean` (`ρ := bootLeft.Ix GF`, the WAL area
and its case; `κ := Option backend.Data`, the open's input), each call's law proved at them:

* `TouchDirAll(DataDir)`: `bootLeft.touchData_law_holds` (`BootLeftLawsProof.lean`);
* `wal.Exist`, `wal.Unsaved`, `removeBackendDurably`, `wal.Discard` and the unreachable `haveWAL` path
  (`BootLeftLawsProof2.lean`, `BootLeftLawsProof3.lean`);
* `bootstrapBackend(cfg, false)` on a database name holding `D` with `bkPreImage D` (`bootLeft.backendS_holds`):
  `bootstrapBackend.specFirstGen` through `bootLeft.backend_of_spec`, `Exist` answering by
  `bootstrapBackend.existHolds.law`; on an interrupted `init`'s leftover, `bootLeft.dbInit.law`.

(F12 (D1), 2026-12-10) Case (D) (`walAreaTornA`): its states and laws are `BootLeftTornD.lean`'s (`sFtL`, `sFvL`,
`sFhL`, `FhL`), its data side the draft's (`BootLeftDWF.lean`, through the bridge `bootLeft.dWF.law`; the pipeline
`BootLeftDWFPipe.lean`), its `haveWAL` path `bootLeft.haveWALD_holds`.

What is left open, taken as hypotheses (none is an axiom): `bootFs.fsCtx.law` (the program's file-extension instances
exist: an environment premise), `bootLeft.dbInit.law` (bbolt's open of an interrupted `init`), and case (D)'s
`bootLeft.dWF.law` (the bridge to the draft) and `bootLeft.tornSnap.law` (the torn path's snapshot-directory pieces);
`bootLeft.haveWALHard.law` and `haveWALTorn.law` are linked results (the Link passes them). Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftLawsProof
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftLawsProof3
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftTornD
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftDWFPipe

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section holds
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootLeft.backend.law` at every open's input `bootLeft.sFx cfg k`** (see the file header). -/
theorem bootLeft.backendS_holds (hB : bootstrapBackend.specFirstGen (GF := GF) (hG := hG))
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (hDb : bootLeft.dbInit.law (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF)
    (h1 : cfg.DataDir'.length < 2 ^ 60) (h2 : bootCfgOk cfg) (h3 : N + 7 + bootWB ≤ backend.wbInit)
    (h4 : storage.dbOpensOk) :
    ∀ k, bootLeft.backend.law cfg N cl Lk Ir (bootLeft.sFx cfg k)
  | none => hDb cfg N cl Lk Ir h1 h2 h3 h4
  | some D => by
    by_cases hP : bkImage.bkPreImage D
    · refine bootLeft.backend_of_spec hB cfg N cl Lk Ir _ D True h1 h2 h3 h4 ?_ hP ?_
      · simp only [bootLeft.sFx]
        iintro %Φ ⟨#Hpkg, Hf, %hp⟩ HΦ
        wp_apply (hExH (config.backendPathOf cfg.DataDir') D) $$ [Hf] as %b ⟨Hf, %hb⟩
        · iframe Hf; try iframe #
        iapply HΦ
        isplitl [Hf]
        · iframe Hf; ipureintro; exact hp
        ipureintro; exact ⟨hb, fun _ => trivial⟩
      · simp only [bootLeft.sFx]
        iintro ⟨Hf, -⟩
        iexact Hf
    · simp only [bootLeft.sFx]
      iintro %Φ ⟨-, -, -, -, -, ⟨-, %hp⟩, -, -⟩ -
      exact (hP hp).elim

/-- **`bootLeft.fs.law`**, from the callees' specs, the environment premise `bootFs.fsCtx.law`, the open law
`bootLeft.dbInit.law`, and case (D)'s: the bridge to the draft data side `bootLeft.dWF.law` (`BootLeftDWF.lean`), the
linked hard and torn paths (`bootLeft.haveWALHard.law`, `bootLeft.haveWALTorn.law`, the Link's) and the torn path's
open `bootLeft.tornSnap.law` (see the file header). -/
theorem bootLeft.fs_law_holds
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (hDis : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Discard.spec (GF := GF) walSrvMr)
    (hRm : removeBackendDurably.spec (GF := GF) (hG := hG))
    (hB : bootstrapBackend.specFirstGen (GF := GF) (hG := hG))
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (hSnap : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (hC : bootFs.fsCtx.law (GF := GF))
    (hDb : bootLeft.dbInit.law (GF := GF) (hG := hG))
    (hBr : bootLeft.dWF.law (GF := GF))
    (hH : bootLeft.haveWALHard.law (GF := GF) (hG := hG))
    (hTn : bootLeft.haveWALTorn.law (GF := GF) (hG := hG))
    (hS : bootLeft.tornSnap.law (GF := GF)) :
    bootLeft.fs.law (GF := GF) (hG := hG) := by
  intro _ _ cfg N cl Lk Ir hnf h1 hd h2 h3 h4
  have hF := fun a => bootLeft.haveWALD_holds hH hTn hS hC cfg N cl Lk Ir hnf h1 hd h2 h3 h4 a
  have hFl : ∀ p : bootLeft.Ix GF, bootLeft.sFhL cfg cl p =
      match p.2 with | .tornD => bootLeft.sFhD cfg cl p.1 | _ => iprop(False) := by
    intro ⟨_, c⟩; cases c <;> rfl
  have hL := bootLeft.haveL_holds cfg (bootLeft.haveRes cfg cl Lk Ir) (bootLeft.sFhD cfg cl) (bootLeft.hvD1 cfg)
    (bootLeft.hvD1 cfg) hF (bootLeft.sFhL cfg cl) hFl
  exact ⟨bootLeft.Ix GF, Option backend.Data, bootLeft.sFw cfg, bootLeft.sFsnL cfg cl, bootLeft.sFx0L cfg cl,
    bootLeft.sFtL cfg cl, bootLeft.sFtL cfg cl, bootLeft.sFvL cfg, bootLeft.sFhL cfg cl, bootLeft.sFhL cfg cl,
    bootLeft.sFx cfg, bootLeft.FhL (bootLeft.hvD1 cfg), bootLeft.FhL (bootLeft.hvD1 cfg),
    bootLeft.touchData_law_holds hT cfg, bootLeft.touchMSL_law_holds hT hBr cfg cl,
    fun p => ⟨bootLeft.snapL_holds hSnap hC cfg cl h1 hd p, bootLeft.walExistL_holds hE hC cfg cl hd p,
      bootLeft.unsavedL_holds hUn hC cfg cl p, (hL p).1, (hL p).2.1, (hL p).2.2,
      bootLeft.rmBackendL_holds hRm hC cfg cl hd p, bootLeft.discardL_holds hDis hC cfg p⟩,
    bootLeft.backendS_holds hB hExH hDb cfg N cl Lk Ir h1 h2 h3 h4⟩

end holds

end EtcdGrove
end Perennial

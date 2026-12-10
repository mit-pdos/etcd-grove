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
`sFhL`, `FhL`); its `haveWAL` path (`Unsaved` not `(true, nil)`) is the open law `bootLeft.haveWALD.law`.

What is left open, taken as hypotheses (none is an axiom): `bootFs.fsCtx.law` (the program's file-extension instances
exist: an environment premise), `bootLeft.touchMS.law` (`TouchDirAll(MemberDir)` at the states),
`bootLeft.snapS.law` (`bootstrapSnapshot` at the states), `bootLeft.dbInit.law` (bbolt's open of an interrupted
`init`) and `bootLeft.haveWALD.law` (case (D)'s `haveWAL` path). Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftLawsProof
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftLawsProof3
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftTornD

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

/-- **`bootLeft.fs.law`**, from the callees' specs, the environment premise `bootFs.fsCtx.law` and the open laws
`bootLeft.touchMS.law`, `bootLeft.snapS.law`, `bootLeft.dbInit.law`, `bootLeft.haveWALD.law` (see the file header). -/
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
    (hC : bootFs.fsCtx.law (GF := GF))
    (hTM : bootLeft.touchMS.law (GF := GF) (hG := hG))
    (hSn : bootLeft.snapS.law (GF := GF) (hG := hG))
    (hDb : bootLeft.dbInit.law (GF := GF) (hG := hG))
    (hW : bootLeft.haveWALD.law (GF := GF) (hG := hG)) :
    bootLeft.fs.law (GF := GF) (hG := hG) := by
  intro _ _ cfg N cl Lk Ir hnf h1 hd h2 h3 h4
  have hW' := fun a => hW cfg a hnf h1 hd h2
  have hF : ∀ a, bootLeft.haveBackend.law cfg (bootLeft.sFhD cfg a) (Classical.choose (hW' a)) ∧
      bootLeft.haveDirW.law cfg (Classical.choose (hW' a)) (Classical.choose (Classical.choose_spec (hW' a))) ∧
      bootLeft.haveTorn.law cfg (Classical.choose (Classical.choose_spec (hW' a))) :=
    fun a => Classical.choose_spec (Classical.choose_spec (hW' a))
  exact ⟨bootLeft.Ix GF, Option backend.Data, bootLeft.sFw cfg, bootLeft.sFsn cfg, bootLeft.sFx0 cfg,
    bootLeft.sFtL cfg, bootLeft.sFtL cfg, bootLeft.sFvL cfg, bootLeft.sFhL cfg, bootLeft.sFhL cfg,
    bootLeft.sFx cfg, bootLeft.FhL (fun a => Classical.choose (hW' a)),
    bootLeft.FhL (fun a => Classical.choose (Classical.choose_spec (hW' a))),
    bootLeft.touchData_law_holds hT cfg, hTM hC cfg,
    fun p => ⟨hSn hC cfg p h1 hd, bootLeft.walExistL_holds hE hC cfg hd p, bootLeft.unsavedL_holds hUn hC cfg p,
      (bootLeft.haveL_holds cfg _ _ hF p).1, (bootLeft.haveL_holds cfg _ _ hF p).2.1,
      (bootLeft.haveL_holds cfg _ _ hF p).2.2,
      bootLeft.rmBackendL_holds hRm hC cfg hd p, bootLeft.discardL_holds hDis hC cfg p⟩,
    bootLeft.backendS_holds hB hExH hDb cfg N cl Lk Ir h1 h2 h3 h4⟩

end holds

end EtcdGrove
end Perennial

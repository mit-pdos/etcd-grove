/- Lean-first (no Rocq counterpart).

**The boot-only realization** (skeleton row F6, etcd-grove-d4 hSC, 2026-12-11; `notes/crash-dev/obligations.md`, row
F6 and risk 2; design `notes/crash-dev/design.md` §7). The boot-only program (`etcd_bootonly_robust.spec`) never calls
`Save` (I-F, I-R: `bootstrap.go:52-158` and `newRaftNode` → `StartNode` run, the server is never started), so its disks
never reach an image: every crash recovers `fresh` (K1's `recover`, `imgR_freshCrash`). `ImgR.bootOnly R` is the
realization `R` with that made part of its families: the WAL at rest carries `mhist (αw w) = []` (no `Save`), there is
no protocol state at an image and no raft crashed state of a keep booted at an image (`ProtoP (.image _) := False`,
`ProtoX := False`), the facade's state is `fresh` exactly when K1's is (`RecRel`), and the boot program's side at an
image is empty (`CodeW`, `CodeD`, `CodeR := False`). Its image-side K3 obligations (`ImgR.Specs`' `walOpen`,
`dataOpen`, `raftOpen`, `protoCrash`, premised on an image, `FacadeImage.lean`) hold vacuously (`bootOnly_specs`);
`restTransfer` and `protoRest` are left at the fresh disk (`BootRest`); its crash law needs neither the committed-log
law nor `protoCrash` (`bootOnly_crash`: a keep booted at an image cannot crash, its WAL's crash law gives `ProtoX`).
`laws_bootOnly` assembles the facade's laws from `ImgR.BootHyps` (the fresh path's `FreshSpecs`, `BootRest`, (4)
`newServer`).

Defs tier: definitions, hypotheses and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeFresh

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs MemberDur DiskImage)
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

local notation "mhist" => Perennial.EtcdGrove.Skel.Model.hist

/-! ## The realization -/

section real
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The boot-only realization over `R`'s families** (I-F, I-R; the boot-only program runs `bootstrap`'s first start,
`bootstrap.go:52-158`, and `newRaftNode` → `StartNode`, `bootstrap.go:670-694`, and never `Save`s, `raft.go:264-296`
being the server's run, which it does not start): the WAL at rest has no `Save` (`mhist (αw w) = []`, I-F); no
protocol state at an image and no crashed raft state of an image-booted keep (I-R); the facade's state is `fresh`
exactly when K1's is (the realization's `RecRel`); nothing for the boot program at an image. -/
def ImgR.bootOnly (R : ImgR GF) : ImgR GF :=
  { R with
    RestW := fun L w => iprop(⌜mhist (R.K.αw w) = []⌝ ∗ R.RestW L w)
    ProtoP := fun L ds => match ds with
      | .fresh => R.ProtoP L .fresh
      | .image _ => iprop(False)
    ProtoX := fun _ _ => iprop(False)
    RecRel := fun ds m => ds = .fresh ∧ m = .fresh
    CodeW := fun _ _ => iprop(False)
    CodeD := fun _ _ => iprop(False)
    CodeR := fun _ _ => iprop(False) }

/-- The boot-only realization's `RecRel` at `.fresh` is K1's `fresh` (`FreshSpecs.relFresh`, discharged). -/
theorem bootOnly_relFresh (R : ImgR GF) (m : Skel.Model.MemberDur R.K.P) :
    (ImgR.bootOnly R).RecRel .fresh m ↔ m = .fresh := by
  simp [ImgR.bootOnly]

/-- The boot-only realization's `RecRel` never relates an image (`ImgR.Hyps.rel`, discharged). -/
theorem bootOnly_rel (R : ImgR GF) (x : DiskImage) (m : Skel.Model.MemberDur R.K.P) :
    ¬ (ImgR.bootOnly R).RecRel (.image x) m := by
  simp [ImgR.bootOnly]

/-- **What is left of `ImgR.Specs` at the boot-only realization** (K3; the fresh disk's at-rest crash):
- `restTransfer` (I-W, I-B; the `Fs` crash of the closed files, `R/WalStoreCrash`'s and `R/DataCrash`'s at-rest crash):
  `ImgR.Specs.restTransfer` at a WAL with no `Save` (`mhist (αw w) = []`: none, or created and unsaved, `wal.go:131-287`);
- `protoRest` (I-R; raft's state before `StartNode`, `raftState … init` and the vacancy, crosses a crash at rest):
  `ImgR.Specs.protoRest` at `.fresh`. -/
structure BootRest [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (R : ImgR GF) :
    Prop where
  restTransfer : ∀ (L0 L L' : GooseLocalGS GF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w d,
    mhist (R.K.αw w) = [] →
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ R.RestW L0 w -∗ R.RestD L0 d -∗ Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗
      R.RestW L' w ∗ R.RestD L' d
  protoRest : ∀ (L0 L L' : GooseLocalGS GF),
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ R.ProtoP L0 .fresh -∗ crashed (hC := L.goose_crashGS) ={⊤}=∗ R.ProtoP L' .fresh

/-- **The boot-only realization meets `ImgR.Specs`** (row F6): the image-side fields vacuously (`walOpen`, `dataOpen`:
the WAL at rest has no `Save`; `raftOpen`: no protocol state at an image; `protoCrash`: no crashed raft state), the
others from `BootRest` (at a WAL with no `Save`, at `.fresh`). -/
theorem bootOnly_specs [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (R : ImgR GF)
    (h : BootRest R) : (ImgR.bootOnly R).Specs where
  restTransfer := by
    intro L0 L L' Q V' w d
    dsimp only [ImgR.bootOnly]
    iintro ⟨%hh, Hw⟩ Hd Hfs Hid Hos
    imod h.restTransfer L0 L L' Q V' w d hh $$ Hw Hd Hfs Hid Hos with ⟨Hw', Hd'⟩
    imodintro
    iframe Hw' Hd'
    ipureintro; exact hh
  protoCrash := by
    intro L L' w d m hm
    dsimp only [ImgR.bootOnly]
    iintro HX - -
    iexfalso; iexact HX
  protoRest := by
    intro L0 L L' ds
    cases ds with
    | fresh => exact h.protoRest L0 L L'
    | image x =>
      dsimp only [ImgR.bootOnly]
      iintro HP -
      iexfalso; iexact HP
  dataOpen := by
    intro L E γd w d hne
    dsimp only [ImgR.bootOnly]
    iintro ⟨%hh, -⟩ - -
    exact absurd hh hne
  walOpen := by
    intro L E γa w C A hne hW
    dsimp only [ImgR.bootOnly]
    iintro ⟨%hh, -⟩ - -
    exact absurd hh hne
  raftOpen := by
    intro L E x
    dsimp only [ImgR.bootOnly]
    iintro HP
    iexfalso; iexact HP

/-- **A running member's crash at the boot-only realization** (`ImgR.runCrash.law`, vacuous: the WAL keep's crash law
gives raft's crashed state, `ProtoX := False`; I-R). It is what the fresh keep's live arm (after the handover at
`Create`'s return, `freshCell`) needs, so the boot-only realization's fresh crash does not depend on whether the
boot program hands over. -/
theorem bootOnly_runCrash [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (R : ImgR GF)
    (Q : Fs.OsState → Fs.OsState → Prop) : ImgR.runCrash.law (ImgR.bootOnly R) Q := by
  intro L L' V' γm RH' hRH γw γd γc γt γa k WK tokW DS tokD _ _ hW hD
  iintro - - HWK - - HtW - - #Hcr - - -
  imod hW $$ HWK HtW Hcr with ⟨%w, %w', %C, %A, -, -, -, -, HP⟩
  iexfalso
  dsimp only [ImgR.bootOnly]
  iexact HP

/-- **(3) crash at the boot-only realization** (the facade's `MemberDiskI.crash.law`; I-F, I-R): a fresh-booted keep
crashes by the fresh path's law (`hFr`, `imgR_freshCrash`); a keep booted at an image cannot crash, as its WAL's crash
law (`walKeep_crash.spec`) gives raft's crashed state, `ProtoX := False`. Neither the committed-log law nor
`protoCrash` is used. -/
theorem bootOnly_crash [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (R : ImgR GF)
    (Q : Fs.OsState → Fs.OsState → Prop) (hFr : ImgR.freshCrash.law (ImgR.bootOnly R) Q) :
    Robust.MemberDiskI.crash.law (ImgR.I (ImgR.bootOnly R)) Q := by
  intro L L' V' γm hL hL'
  iintro Hk Hlc #Hcr Hfs Hid Hos
  simp only [ImgR.I]
  iunfold keepI at Hk
  icases Hk with (Hk | Hk)
  rotate_left
  · iapply hFr L L' V' γm hL hL' $$ Hk Hlc Hcr Hfs Hid Hos
  iunfold keepImg at Hk
  icases Hk with ⟨%γw, %γd, %γc, %γt, %γa, %k, %WK, %tokW, %DS, %tokD, %hsp, -, -, HWK, -, -, HtW, -⟩
  obtain ⟨-, -, hW, -⟩ := hsp
  imod hW $$ HWK HtW Hcr with ⟨%w, %w', %C, %A, -, -, -, -, HP⟩
  iexfalso
  dsimp only [ImgR.bootOnly]
  iexact HP

end real

/-! ## The boot-only hypotheses and laws -/

section laws

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **What the boot-only realization over `R` needs for member `i`** (the K3 obligations of the boot-only statement;
I-F, I-R, I-W, I-B; `bootstrap.go:52-158`): the fresh path's (`FreshSpecs` at `ImgR.bootOnly R`; its `relFresh` is
`bootOnly_relFresh`), the fresh disk's at-rest crash (`BootRest`), and (4) `newServer` (whose image case is vacuous:
the code at an image is `False`). No image-side spec, no committed-log law, no `RecRel` at an image. -/
structure ImgR.BootHyps (R : ImgR etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) :
    Prop where
  rest : BootRest R
  fr : FreshSpecs (ImgR.bootOnly R) c d bl i
  newServer : Robust.MemberDiskI.newServer.law (ImgR.I (ImgR.bootOnly R)) c d bl i

/-- **The interface's laws at the boot-only realization** (`MemberDiskI.Laws`): (1) `imgR_first`, (2) `imgR_boot`
(its image case vacuous), (3) `bootOnly_crash`, (5) `imgR_restCrash`, (4) from the hypotheses. -/
theorem laws_bootOnly (R : ImgR etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (h : ImgR.BootHyps R c d bl i) : Robust.MemberDiskI.Laws (ImgR.I (ImgR.bootOnly R)) c d bl i := by
  exact {
    first := imgR_first _ c d bl i h.fr
    boot := imgR_boot _ (bootOnly_specs R h.rest) (memberClD c d bl) (memberIdD d i)
      (fun x m hm => absurd hm (bootOnly_rel R x m)) (imgR_bootFresh _ c d bl i h.fr)
    crash := bootOnly_crash R etcdCQ (imgR_freshCrash _ c d bl i h.fr (bootOnly_runCrash R etcdCQ))
    restCrash := imgR_restCrash _ (bootOnly_specs R h.rest) (memberClD c d bl) etcdCQ
    newServer := h.newServer }

end laws

end Skel
end etcd_dist
end EtcdGrove
end Perennial

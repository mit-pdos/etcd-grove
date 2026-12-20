/- Lean-first (no Rocq counterpart).

**The boot-only realization** (skeleton row F6, etcd-grove-d4 hSC, 2026-12-11; `notes/crash-dev/obligations.md`, row
F6, risk 2 and "Vacuity audit"; design `notes/crash-dev/design.md` §7). The boot-only program (`etcd_bootonly_robust.spec`,
`MainBootOnly`) runs `NewServer` and returns; it never calls `EtcdServer.Start` (`server.go:531`), so no `Save` and no
apply runs (`raft.go:182-276`, the goroutine `Start` starts) and the fresh keep never hands over (`fresh_handover` is at
`Start`): every crash is in the handover cell's pre-handover arm and recovers `fresh`. `ImgR.bootOnly R` is the
realization `R` with that made part of its families: the WAL at rest carries `mhist (αw w) = []` (no `Save`); there is
no protocol state at an image, no restart code, no crashed live-WAL state and no live handles (`ProtoP (.image _)`,
`CodeW`, `CodeD`, `CodeR (.image _)`, `ProtoX`, `CodeWF`, `CodeDF := False`, each unreachable, `ImgR.bootOnly`'s
docstring); the facade's state is `fresh` exactly when K1's is (`RecRel`). The families the program reaches (the
pre-handover parts, `ProtoP .fresh`, the started node `CodeR .fresh`) are `R`'s. Its image-side K3 obligations
(`ImgR.Specs`' `walOpen`, `dataOpen`, `protoCrash`, premised on an image, `FacadeImage.lean`) hold vacuously
(`bootOnly_specs`); `restTransfer` and `protoRest` are left at the fresh disk (`BootRest`); its crash law needs neither
the committed-log law nor `protoCrash` (`bootOnly_crash`). `laws_bootOnly` assembles the facade's laws from
`ImgR.BootHyps` (the fresh path's `FreshSpecs`, `BootRest`, (4) `newServer`).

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

/-- **The boot-only realization over `R`'s families** (I-F, I-R; the boot-only program, `MainBootOnly`,
`examples/etcd/dist/server/server.go:107-128`, runs `NewServer` and returns: `bootstrap`'s first start,
`bootstrap.go:52-158`, `newRaftNode` → `StartNode`, `bootstrap.go:670-694`, the constructors; it never calls
`EtcdServer.Start`, `server.go:531`, so the raft loop that `Save`s and applies, `raft.go:182-276`, never runs, and
the fresh keep's handover at `Start`, `fresh_handover`, is never reached). Every family the code reaches is `R`'s:
the pre-handover parts (`PreW`, `PreD`, `PreR`), `ProtoP L .fresh`, the started node `CodeR L .fresh`, the stores'
interfaces. Each family set to `False` here is unreachable in that program, with its reason:
* `ProtoP L (.image _)`, `CodeW`, `CodeD`, `CodeR L (.image _)`: a restart from an image needs a WAL with a `Save`
  (`recover`), and no `Save` runs (no `Start`);
* `ProtoX`, `CodeWF`, `CodeDF`, `SD`: the live WAL's crashed state, the code's live handles and the live WAL's
  records' certificates (I-S) exist only after the handover at `Start`, which is never called;
* `CrD` (`False`), `CrW` (`True`): the running WAL's crash and its leftover for the data side (R1) are only used by a
  running member's crash (`imgR_runCrash`), which needs the live keep, after `Start`.
The WAL at rest has no `Save` (`mhist (αw w) = []`, I-F); the facade's state is `fresh` exactly when K1's is. -/
def ImgR.bootOnly (R : ImgR GF) : ImgR GF :=
  { R with
    RestW := fun L w => iprop(⌜mhist (R.K.αw w) = []⌝ ∗ R.RestW L w)
    ProtoP := fun L ds => match ds with
      | .fresh => R.ProtoP L .fresh
      | .image _ => iprop(False)
    ProtoX := fun _ _ => iprop(False)
    RecRel := fun ds m => ds = .fresh ∧ m = .fresh
    CodeW := fun _ _ _ => iprop(False)
    CodeD := fun _ _ _ => iprop(False)
    CodeR := fun L γw ds => match ds with
      | .fresh => R.CodeR L γw .fresh
      | .image _ => iprop(False)
    CodeWF := fun _ _ _ _ => iprop(False)
    CodeDF := fun _ _ _ _ => iprop(False)
    BuiltR := fun _ _ _ _ _ _ _ _ _ => iprop(False)
    SD := fun _ _ _ _ => iprop(False)
    CrW := fun _ _ _ _ => iprop(True)
    CrD := fun _ _ _ _ => iprop(False)
    CrI := fun _ _ => iprop(True)
    NR := fun _ _ => iprop(False) }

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
  `ImgR.Specs.restTransfer` at a WAL with no `Save` (`mhist (αw w) = []`: none, or created and unsaved, `wal.go:131-287`),
  with its premises (`L0 = atCtx L`, `L'` in the deployment's Go context, W1, the crashing generation's `crashed`: the
  WAL r5 finding, hSC 2026-12-11, our spec gaps; `ImgR.Specs`' docstring);
- `protoRest` (I-R; raft's state before `StartNode`, `raftState … init` and the vacancy, crosses a crash at rest):
  `ImgR.Specs.protoRest` at `.fresh`. -/
structure BootRest [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (R : ImgR GF) :
    Prop where
  restTransfer : ∀ (L0 L L' : GooseLocalGS GF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w d,
    L0 = atCtx L → L'.goose_go_local_context = lctx → (∀ st st', Q st st' → WalFs.W1 walCodec st st') →
    mhist (R.K.αw w) = [] →
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ R.RestW L0 w -∗ R.RestD L0 w d -∗ crashed (hC := L.goose_crashGS) -∗ Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗
      R.RestW L' w ∗ R.RestD L' w d
  protoRest : ∀ (L0 L L' : GooseLocalGS GF),
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ R.ProtoP L0 .fresh -∗ crashed (hC := L.goose_crashGS) ={⊤}=∗ R.ProtoP L' .fresh

/-- **The boot-only realization meets `ImgR.Specs`** (row F6): the image-side fields vacuously (`walOpen`, `dataOpen`:
the WAL at rest has no `Save`; `protoCrash`: no crashed raft state), the
others from `BootRest` (at a WAL with no `Save`, at `.fresh`). -/
theorem bootOnly_specs [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (R : ImgR GF)
    (h : BootRest R) : (ImgR.bootOnly R).Specs where
  nrPers := fun _ _ => by show Persistent iprop(False); infer_instance
  nrBlank := fun _ _ => by show _ ∗ iprop(False) ⊢ _; iintro ⟨-, %hF⟩; exact hF.elim
  nrCrash := by
    intro L L' w w' _ _
    show ⊢ iprop(False) -∗ _
    iintro %hF; exact hF.elim
  restTransfer := by
    intro L0 L L' Q V' w d hL0 hL' hQ
    dsimp only [ImgR.bootOnly]
    iintro ⟨%hh, Hw⟩ Hd #Hcr Hfs Hid Hos
    imod h.restTransfer L0 L L' Q V' w d hL0 hL' hQ hh $$ Hw Hd Hcr Hfs Hid Hos with ⟨Hw', Hd'⟩
    imodintro
    iframe Hw' Hd'
    ipureintro; exact hh
  crashW := by
    intro L L' Q V'
    dsimp only [ImgR.bootOnly]
    iintro - -
    itrivial
  crashI := by
    intro L L'
    dsimp only [ImgR.bootOnly]
    iintro -
    itrivial
  restTransferD := by
    intro L0 L L' Q V' w d hL0 hL' hQ
    dsimp only [ImgR.bootOnly]
    iintro - HD -
    iexfalso; iexact HD
  protoCrash := by
    intro L L' w d m γw γr hm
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
    intro L E γd w d C A hne hM
    dsimp only [ImgR.bootOnly]
    iintro - ⟨%hh, -⟩ - - -
    apply absurd _ hne
    show Perennial.EtcdGrove.Skel.Model.allBlank R.K.P (mhist (R.K.αw w))
    rw [hh]; exact Perennial.EtcdGrove.Skel.Model.allBlank_nil
  walOpen := by
    intro L E γd γf w d C A x m hne hW hm hrel
    dsimp only [ImgR.bootOnly]
    iintro ⟨%hh, -⟩ - - - - -
    apply absurd _ hne
    show Perennial.EtcdGrove.Skel.Model.allBlank R.K.P (mhist (R.K.αw w))
    rw [hh]; exact Perennial.EtcdGrove.Skel.Model.allBlank_nil

/-- **A running member's crash at the boot-only realization** (`ImgR.runCrash.law`, vacuous: the WAL keep's crash law
gives raft's crashed state, `ProtoX := False`; I-R). It is what the fresh keep's live arm needs, entered only at the
handover at `EtcdServer.Start` (`fresh_handover`), which the boot-only program never calls (`MainBootOnly` returns
after `NewServer`, `examples/etcd/dist/server/server.go:125-127`): unreachable there. -/
theorem bootOnly_runCrash [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (R : ImgR GF)
    (Q : Fs.OsState → Fs.OsState → Prop) : ImgR.runCrash.law (ImgR.bootOnly R) Q := by
  intro L L' V' γm RH' RU' FU' γw γr hL hL' hRH γd γc γt γa k SD WLb HN WK tokW DS tokD _ _ hW hD
  iintro - - HWK - - HtW - - #Hcr - - -
  ihave HCW : (ImgR.bootOnly R).CrW L L' Q V' $$ []
  · dsimp only [ImgR.bootOnly]; itrivial
  imod hW $$ HWK HtW HCW Hcr with ⟨%w, %w', %C, %A, -, -, -, -, -, -, HP, -⟩
  iexfalso
  dsimp only [ImgR.bootOnly]
  iexact HP

/-- **(3) crash at the boot-only realization** (the facade's `MemberDiskI.crash.law`; I-F, I-R): a fresh-booted keep
crashes by the fresh path's law (`hFr`, `imgR_freshCrash`); a keep booted at an image cannot crash, as its WAL's crash
law (`walKeep_crash.spec`) gives raft's crashed state, `ProtoX := False`. Neither the committed-log law nor
`protoCrash` is used. -/
theorem bootOnly_crash [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (R : ImgR GF)
    (Q : Fs.OsState → Fs.OsState → Prop) (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hFr : ImgR.freshCrash.law (ImgR.bootOnly R) Q) :
    Robust.MemberDiskI.crash.law (ImgR.I (ImgR.bootOnly R)) Q := by
  intro L L' V' γm hL hL'
  iintro Hk Hlc #Hcr Hfs Hid Hos
  simp only [ImgR.I]
  iunfold keepI at Hk
  icases Hk with (Hk | Hk)
  rotate_left
  · iapply hFr L L' V' γm hL hL' $$ Hk Hlc Hcr Hfs Hid Hos
  iunfold keepImg at Hk
  icases Hk with ⟨%γw, %γd, %γf, %γc, %γt, %γa, %γr, %k, %WK, %tokW, %DS, %tokD, %hsp, -, -, HWK, -, -, HtW, -⟩
  obtain ⟨-, -, hW, -⟩ := hsp
  ihave HCW : (ImgR.bootOnly R).CrW L L' Q V' $$ []
  · dsimp only [ImgR.bootOnly]; itrivial
  -- (W77) the WAL keep's credit (`ImgR.walCrash`), one of the crash's `crashCredits`
  ihave Hl1 := lc_weaken 1 (by unfold Robust.crashCredits; omega) $$ Hlc
  ihave HtW1 : iprop(£ 1 ∗ tokW) $$ [Hl1 HtW]
  · iframe Hl1 HtW
  imod hW L' Q V' hL' hQ $$ HWK HtW1 HCW Hcr with ⟨%w, %w', %C, %A, -, -, -, -, -, -, HP, -⟩
  iexfalso
  dsimp only [ImgR.bootOnly]
  iexact HP

end real

/-! ## The boot-only hypotheses and laws -/

section laws

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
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
  -- (#99 boot9) without `wal.Exist`: `MainBootOnly` calls `NewServer` directly
  newServer0 : Robust.MemberDiskI.newServer0.law (ImgR.IB (ImgR.bootOnly R)) c d bl i

/-- **The interface's laws at the boot-only realization** (`MemberDiskI.LawsB`): (1) `imgR_first`, (2) `imgR_boot`
(its image case vacuous), (3) `bootOnly_crash`, (5) `imgR_restCrash`, (4) from the hypotheses. Not (6) `start`
(batch 3, L8): `MainBootOnly` returns after `NewServer` and never calls `Start`, so the boot-only theorem takes
`LawsB` and drops (4)'s built row. -/
theorem laws_bootOnly (R : ImgR etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (h : ImgR.BootHyps R c d bl i) : Robust.MemberDiskI.LawsB0 (ImgR.IB (ImgR.bootOnly R)) c d bl i := by
  exact {
    first := imgR_first _ c d bl i h.fr
    boot := imgR_boot _ (bootOnly_specs R h.rest) (memberClD c d bl) (memberIdD d i)
      (fun x m hm => absurd hm (bootOnly_rel R x m)) (imgR_bootFresh _ c d bl i h.fr)
    crash := bootOnly_crash R etcdCQ (fun _ _ h => h.2) (imgR_freshCrash _ c d bl i h.fr (bootOnly_runCrash R etcdCQ))
    restCrash := imgR_restCrash _ (bootOnly_specs R h.rest) (memberClD c d bl) etcdCQ (fun _ _ h => h.2)
    newServer0 := h.newServer0 }

end laws

end Skel
end etcd_dist
end EtcdGrove
end Perennial

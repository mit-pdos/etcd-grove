/- Lean-first (no Rocq counterpart).

**`SrvLent.rmOpt` at the born store's ticket** (I-S, I-B, I-W; data-r5 lead 9, ledger "The install ticket indexed by
the backend's names"): a start mode whose ticket is the born store's run row with its member receipt (`bornActive … γB i`, the restart mode's
`Tk`/`TkS`, `RestartDMB.lean`), whose removal facts are the generation's (`rmTB γf WLb`), whose local hook `Own` follows
from the floor's lower bound and whose WAL bound `Cb` gives `WLb` has the floor raise at the durable commit
(`SrvLent.rmOpt`). The server's sync at the applied index `ai` (`srvKVSyncedAt E ai`) reaches the ticket's commit
invariant because both are at the backend's names `d.γB` (`srvSnapResL` passes them to the ticket): its sync output
gives the cap's receipt at `ai` (`srvKVSyncedAt_cap`), and the store raises the floor to it (`bornRunCode_rmSup`).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRmSup
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SnapOwnSynced

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend

section rmOpt
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-S, I-B, I-W) **The floor raise at a born ticket** (see the module docstring): at a start mode `Ld` whose ticket at
every backend's names `γB` is the born store's run row at `γB`, whose removal facts include the generation's, whose local
hook follows from the floor's lower bound and whose WAL bound gives the generation's (persistent, downward closed)
`WLb`, the mode's removal supply holds. -/
theorem bornTicket_rmOptT (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    [∀ j, Timeless (WLb j)] [∀ j, Persistent (WLb j)] (hW : ∀ j k, j ≤ k → (WLb k ⊢ WLb j)) (Ld : SrvLent GF)
    (Px : IProp GF) [Persistent Px]
    (hTk : ∀ (γB : BNames) (i J : Ino) (a : w64), Ld.Tk γB i J a = iprop(bornActive c img eqD L γd γf WLb γB i a ∗ Px))
    (hRm : ∀ j, rmTB (GF := GF) γf WLb j ⊢ Ld.Rm j)
    (hOwn : ∀ ai : w64, letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      monoNatLbOwn (GF := GF) γf (uint.nat ai) ⊢ Ld.Own ai)
    (hCb : ∀ n, Ld.Cb n ⊢ WLb n)
    -- (I-W; WAL lead 82) the raise's positive-WAL witness is the mode's `Hn` (lead 80's `srvRmSup`)
    (hHn : Ld.Hn ⊢ floorNz γf)
    -- (ledger "Amendment D1 item 6") at any batch-lock family: the sync reads only the stop channels' tag
    (TMf : Cluster → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    SrvLent.rmOptT (GF := GF) TMf (some Ld) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  intro s E γA cl a ai hle
  iunfold srvRmSup
  iintro !> #Hsync Hn Hres Hnc
  ihave #Hnz0 := hHn $$ Hn
  ihave #Hnz : □ (⌜0 < uint.nat ai⌝ → floorNz γf) $$ []
  · iintro !> -; iexact Hnz0
  simp only [srvSnapResL]
  icases Hres with ⟨%i, %J, %d, %al, %dd, %hbk, #Hst, Hbo, #Hal, #Hdd, Hp, #HdfOff, #Hbf, Htk⟩
  ihave Htk : iprop(bornActive c img eqD L γd γf WLb d.γB i a ∗ Px) $$ [Htk]
  · rw [← hTk d.γB i J a]; iexact Htk
  icases Htk with ⟨Htk, #Hpx⟩
  iunfold bornActive at Htk
  icases Htk with ⟨⟨%owner, Htk⟩, #Hmem⟩
  -- the cap's receipt at `ai`, from the server's sync at the ticket's own backend `d.γB`
  ihave Hcap : iprop(∀ (γs : GName) (r : GName × Ino × Option Nat × GName), runWriterB c L γf γs r d.γB owner -∗
      |={⊤}=> runCapB owner r.2.2.2 (uint.nat ai)) $$ []
  · iintro %γs %r #Hrh
    cases owner with
    | none =>
      isimp only [runWriterB, runHBAt] at Hrh
      icases Hrh with ⟨%P, %W, %Pk, %gic, %gout, %Hk, %Pr, #Hci, -⟩
      iunfold cmtInvKc at Hci
      icases Hci with ⟨-, -, -, -, #Hg, #Hsv, -⟩
      isimp only [runCapB]
      iapply (srvKVSyncedAt_cap E ai d i cl γA r.2.2.2 gout hbk ⊤ (TMf cl)) $$ [$Hsync $Hst $Hg $Hsv]
    | some ρ =>
      isimp only [runWriterB] at Hrh
      icases Hrh with ⟨%P, %W, %Pk, %Pkh, %A, %Pr, %IC, %Hk, %gic, %gout, -, #Hci⟩
      iunfold cmtInvKcH at Hci
      icases Hci with ⟨-, -, -, -, #Hg, #Hsv, -⟩
      isimp only [runCapB]
      iapply (srvKVSyncedAt_live E ai d i cl γA ρ r.2.2.2 gout hbk ⊤ (TMf cl)) $$ [$Hsync $Hst $Hg $Hsv]
  have ha : uint.nat ai ≤ uint.nat a := by
    have := uint_nat_eq ai
    have := uint_nat_eq a
    omega
  imod (bornRunCode_rmSup c img eqD L γd γf WLb hW d.γB i (uint.nat ai) a ha owner) $$ [Htk Hcap] Hnc with
    ⟨Hnc, Htk, #Hlb, #Hrm⟩
  · iframe Htk Hcap Hnz
  imodintro
  iframe Hnc
  isplitl [Hbo Hp Htk]
  · iexists i, J, d, al, dd
    iframe Hst Hbo Hal Hdd Hp HdfOff Hbf
    isplitr
    · ipureintro; exact hbk
    rw [hTk d.γB i J a]
    iunfold bornActive
    iframe Hmem Hpx
    iexists owner; iexact Htk
  isplitr
  · iintro !>
    iapply (hOwn ai) $$ Hlb
  iintro !> HCb %j %hj
  ihave #HWb := (hCb (uint.nat ai)) $$ HCb
  iapply (hRm j)
  iapply Hrm $$ [HWb] %j
  · iexact HWb
  ipureintro
  have := uint_nat_eq j
  have := uint_nat_eq ai
  omega

/-- `bornTicket_rmOptT` at the default batch-lock family (`SrvLent.rmOpt`, the statement before ledger "Amendment D1
item 6"). -/
theorem bornTicket_rmOpt (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    [∀ j, Timeless (WLb j)] [∀ j, Persistent (WLb j)] (hW : ∀ j k, j ≤ k → (WLb k ⊢ WLb j)) (Ld : SrvLent GF)
    (Px : IProp GF) [Persistent Px]
    (hTk : ∀ (γB : BNames) (i J : Ino) (a : w64), Ld.Tk γB i J a = iprop(bornActive c img eqD L γd γf WLb γB i a ∗ Px))
    (hRm : ∀ j, rmTB (GF := GF) γf WLb j ⊢ Ld.Rm j)
    (hOwn : ∀ ai : w64, letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      monoNatLbOwn (GF := GF) γf (uint.nat ai) ⊢ Ld.Own ai)
    (hCb : ∀ n, Ld.Cb n ⊢ WLb n)
    (hHn : Ld.Hn ⊢ floorNz γf) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    SrvLent.rmOpt (GF := GF) (some Ld) :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  bornTicket_rmOptT c img eqD L γd γf WLb hW Ld Px hTk hRm hOwn hCb hHn (@metaTMR _ _ _ _ _)

end rmOpt

end Skel
end etcd_dist
end EtcdGrove
end Perennial

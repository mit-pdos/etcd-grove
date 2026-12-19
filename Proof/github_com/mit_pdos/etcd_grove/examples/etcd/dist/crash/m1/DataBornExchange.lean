/- Lean-first. The member's inode share across defragmentation. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDMB

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend

section mode
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Select the installed writer once, while the open record still owns
the exchange token. After this step the registry can resolve a crash at
any later inode for which the running row owns the actual quarter. -/
theorem runWriterB_exchange (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (WLb : Nat → IProp GF)
    (E : CoPset) (hE : (↑backend.inoMN : CoPset) ⊆ E) (hH : (↑dataHNB : CoPset) ⊆ E) :
    letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
    dataHandB c img L γf WLb g ∗
      runWriterB c L γf g.γb r γB (some ρ) ∗
      runSwapIdB r.1 (runNamesB γB) ∗ backend.inoPark γB.db r.2.1 (gqOf r.1) ∗
      runPinB g r.1 r.2.1 r.2.2.1 r.2.2.2 (some ρ) ∗ tokQ r.1 ⊢
    |={E}=> runMovedPinB g r ρ γB.db.ino r.2.1 := by
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  simp only [runPinB, tokQ, runMovedPinB]
  iintro ⟨#Hhand, #Hw, #Hid, #Hp, ⟨Hl, %D, -, Hlc⟩, Ht, Hq⟩
  iunfold dataHandB at Hhand
  icases Hhand with ⟨-, #Hinv⟩
  ihave Hh := backend.inoHold_init γB.db r.2.1 (gqOf r.1) $$ [$Hp $Hq]
  imod backend.inoHold_take γB.db r.2.1 (gqOf r.1) r.2.1 E hE $$ Hh with ⟨-, Hi⟩
  -- Spend the credit released by retiring the open record to read the registry.
  imod inv_acc hH $$ Hinv with ⟨Hreg, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hreg with Hreg
  iunfold dataHBB at Hreg
  icases Hreg with ⟨HI, HO, Hk, HS⟩
  imod Robust.dataReg_add g.γK (runSlotB c L γf g.γb) (r, some (ρ, γB.db.ino))
    $$ [Hk] with ⟨Hk, #Hpin⟩
  · iframe Hk
    isimp only [runSlotB]
    iexists γB
    iframe Hid Hp Hw
    ipureintro; rfl
  imod Hclose $$ [HI HO Hk HS] with -
  · inext; iunfold dataHBB; iframe HI HO Hk HS
  imodintro
  iunfold backend.inoCur at Hi
  iframe Hpin Hi Hl Ht

/-- Later swaps borrow exactly the member's quarter. Restoring it at the
replacement file reuses the same registry entry and retirement name. -/
theorem runMovedPinB_lend (g : DataGB) (r : GName × Ino × Option Nat × GName)
    (ρ : GName) (γB : BNames) (cur : Ino) (L : GooseLocalGS GF) :
    letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
    runMovedPinB (GF := GF) g r ρ γB.db.ino cur ⊢
    backend.inoCur γB.db (1 : Qp).half.half cur ∗
      ∀ next : Ino, backend.inoCur γB.db (1 : Qp).half.half next -∗
        runMovedPinB g r ρ γB.db.ino next := by
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  unfold runMovedPinB backend.inoCur
  iintro ⟨#Hp, Hi, Hl, Ht⟩
  iframe Hi
  iintro %next Hi
  iframe Hp Hi Hl Ht

/-- Adapt the member share to the backend's rename hook. Code supplies
the returned hold at the new inode. No registration, credit or second
exchange token is needed, even on the second and later defrags. -/
theorem runMovedPinB_for_move (g : DataGB) (r : GName × Ino × Option Nat × GName)
    (ρ : GName) (γB : BNames) (cur : Ino) (L : GooseLocalGS GF)
    (E : CoPset) (hE : (↑backend.inoMN : CoPset) ⊆ E) :
    letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
    runMovedPinB (GF := GF) g r ρ γB.db.ino cur ∗ backend.inoPark γB.db r.2.1 (gqOf r.1) ⊢
    backend.inoHold γB.db r.2.1 (gqOf r.1) cur ∗
      ∀ next : Ino, backend.inoHold γB.db r.2.1 (gqOf r.1) next -∗
        |={E}=> runMovedPinB g r ρ γB.db.ino next := by
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hpin, #Hp⟩
  icases runMovedPinB_lend g r ρ γB cur L $$ Hpin with ⟨Hi, Hback⟩
  isplitl [Hi]
  · iapply backend.inoHold_of_cur γB.db r.2.1 (gqOf r.1) cur $$ [$Hp $Hi]
  iintro %next Hh
  imod backend.inoHold_take γB.db r.2.1 (gqOf r.1) next E hE $$ Hh with ⟨-, Hi⟩
  imodintro
  iapply Hback $$ %next Hi

/-- The running state can be closed at the replacement inode without
changing the phase in the ticket or recovering an exchange token. -/
theorem runFileB_moved (g : DataGB) (r : GName × Ino × Option Nat × GName)
    (ρ γi : GName) (cur : Ino) (L : GooseLocalGS GF) :
    letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
    runInoIdB (GF := GF) r.1 γi ∗ runMovedPinB g r ρ γi cur ⊢
    runFileB g r.2.1 r.1 cur r.2.2.1 r.2.2.2 (some ρ) ∗ runTokenB r.1 (some ρ) := by
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  simp only [runMovedPinB, runFileB, runTokenB]
  iintro ⟨#Hid, #Hp, Hi, Hl, Ht⟩
  iframe Hl Ht
  iright
  iexists γi
  iframe Hid Hi
  iExactEq Hp; rfl

/-- Prepare the selected row for defrag. An original record funds the
exchange. An exchanged record already holds its share under its registered
name. Agreement with the cell identifies that name on every later swap. -/
theorem runFileB_select (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName) (cur : Ino)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (WLb : Nat → IProp GF)
    (E : CoPset) (hE : (↑backend.inoMN : CoPset) ⊆ E) (hH : (↑dataHNB : CoPset) ⊆ E) :
    letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
    dataHandB c img L γf WLb g ∗ runWriterB c L γf g.γb r γB (some ρ) ∗
      runSwapIdB r.1 (runNamesB γB) ∗ backend.inoPark γB.db r.2.1 (gqOf r.1) ∗
      runFileB g r.2.1 r.1 cur r.2.2.1 r.2.2.2 (some ρ) ∗ runTokenB r.1 (some ρ) ⊢
    |={E}=> runMovedPinB g r ρ γB.db.ino cur := by
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  simp only [runFileB, runTokenB]
  iintro ⟨#Hhand, #Hw, #Hid, #Hp, ⟨Hl, Hpin⟩, Ht⟩
  icases Hpin with (⟨%he, Hq, Hrec⟩ | ⟨%γi, #Hid', #Hpin, Hi⟩)
  · subst cur
    imod runWriterB_exchange c L γf g r γB ρ img WLb E hE hH $$ [Hl Hq Hrec Ht] with Hm
    · isimp only [runPinB, tokQ]; iframe Hhand Hw Hid Hp Hl Hq Hrec Ht
    imodintro
    iexact Hm
  iunfold runInoIdB at Hid'
  icases Hid' with ⟨%rest, #Hid'⟩
  ihave %ha := runSwapIdB_agree r.1 (γi, rest) (runNamesB γB) $$ [$Hid' $Hid]
  have he : γi = γB.db.ino := congrArg Prod.fst ha
  subst γi
  imodintro
  iunfold runMovedPinB
  iframe Hi Hl Ht
  iExactEq Hpin; rfl

/-- The cell keeps a persistent binding for this particular opening.
A subsequent snapshot install gets a new binding from its own open. -/
def runMoveCellB (L : GooseLocalGS GF) (γt : GName) (opened : Ino) (γB : BNames) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(runSwapIdB γt (runNamesB γB) ∗ backend.inoPark γB.db opened (gqOf γt))

instance runMoveCellB_persistent (L : GooseLocalGS GF) (γt : GName) (opened : Ino) (γB : BNames) :
    Persistent (runMoveCellB L γt opened γB) := by
  unfold runMoveCellB; infer_instance

/-- The ordinary open consumes the tokens as before. The second output
is kept by the caller until the backend returns its parked quarter. -/
theorem tokQ_alloc_cell (L : GooseLocalGS GF) :
    letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ |==> ∃ γt : GName, tokQ (GF := GF) γt ∗
      (∀ (γB : BNames) (opened : Ino), backend.inoPark γB.db opened (gqOf γt) -∗
        |==> runMoveCellB L γt opened γB) := by
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro
  imod tokQ_alloc_for_move (GF := GF) with ⟨%γt, Ht, Hset⟩
  imodintro
  iexists γt
  iframe Ht
  iintro %γB %opened #Hp
  imod Hset $$ %(runNamesB γB) with #Hi
  imodintro
  iunfold runMoveCellB
  iframe Hi Hp

/-- Borrow the member's hold for the backend rename step, then return it
at the file chosen by the step. Both sides use the very same ticket r,
so the result can be used as the input to the next defrag. -/
theorem runFileB_for_move (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName) (cur : Ino)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (WLb : Nat → IProp GF)
    (E : CoPset) (hE : (↑backend.inoMN : CoPset) ⊆ E) (hH : (↑dataHNB : CoPset) ⊆ E) :
    letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
    dataHandB c img L γf WLb g ∗ runWriterB c L γf g.γb r γB (some ρ) ∗
      runMoveCellB L r.1 r.2.1 γB ∗
      runFileB g r.2.1 r.1 cur r.2.2.1 r.2.2.2 (some ρ) ∗ runTokenB r.1 (some ρ) ⊢
    |={E}=> backend.inoHold γB.db r.2.1 (gqOf r.1) cur ∗
      ∀ next : Ino, backend.inoHold γB.db r.2.1 (gqOf r.1) next -∗
        |={E}=> runFileB g r.2.1 r.1 next r.2.2.1 r.2.2.2 (some ρ) ∗ runTokenB r.1 (some ρ) := by
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  unfold runMoveCellB
  iintro ⟨#Hhand, #Hw, ⟨#Hi, #Hp⟩, Hfile, Htok⟩
  imod runFileB_select c L γf g r γB ρ cur img WLb E hE hH
    $$ [$Hhand $Hw $Hi $Hp $Hfile $Htok] with Hm
  icases runMovedPinB_for_move g r ρ γB cur L E hE $$ [$Hm $Hp] with ⟨Hhold, Hclose⟩
  imodintro
  iframe Hhold
  iintro %next Hnew
  imod Hclose $$ %next Hnew with Hm
  imodintro
  ihave #Hino := runSwapIdB_ino r.1 γB $$ Hi
  iapply runFileB_moved g r ρ γB.db.ino next L $$ [$Hino $Hm]

end mode

end Skel
end etcd_dist
end EtcdGrove
end Perennial

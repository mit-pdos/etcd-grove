/- The member's pending database rename and its receipt at sync or crash. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornDefrag
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornOpen

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend

section permission
variable {GF : BundledGFunctors} [AllG GF]

/-- At rest the member and the server cell each hold one half of the
permission allocated at open. Neither side alone can start a loan.
The cell's half rules out a pending rename, and a borrower's receipt
rules out a settled member when the borrower comes back at sync. -/
def runIdleB (γf : GName) : IProp GF :=
  runPermPartB γf (1 : Qp).half none

instance runIdleB_timeless (γf : GName) : Timeless (runIdleB (GF := GF) γf) := by
  unfold runIdleB; infer_instance

theorem runPermitB_split (γf : GName) :
    runPermitB (GF := GF) γf ⊢ runIdleB γf ∗ runIdleB γf := by
  unfold runPermitB runIdleB runPermPartB
  iintro ⟨%p, %hp, Hg⟩
  icases (ghostVar_split_half _ 1 _).1 $$ Hg with ⟨H1, H2⟩
  isplitl [H1]
  · iexists p; iframe H1; ipureintro; exact hp
  iexists p; iframe H2; ipureintro; exact hp

theorem runPermitB_join [GooseExts] (γf : GName) :
    runIdleB (GF := GF) γf ∗ runIdleB γf ⊢ runPermitB γf := by
  unfold runPermitB runIdleB runPermPartB
  iintro ⟨⟨%p, %hp, H1⟩, %p', %hp', H2⟩
  obtain rfl := pinAtF_uniq hp hp'
  iexists p
  isplitr; · ipureintro; exact hp
  iapply (ghostVar_split_half (gqOf p) 1 _).2 $$ [$H1 $H2]

theorem runIdleB_exclude [GooseExts] (γf : GName) (a : RunLoanB) :
    runIdleB (GF := GF) γf ∗ runReceiptB γf a ⊢ False := by
  unfold runIdleB runReceiptB runPermPartB
  iintro ⟨⟨%p, %hp, H1⟩, %p', %hp', H2⟩
  obtain rfl := pinAtF_uniq hp hp'
  ihave %he := ghostVar_agree (gqOf p) _ _ _ _ $$ H1 H2
  cases he

end permission

section mode
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

open Perennial.EtcdGrove.Robust (atCtxD)

/-- Resources the member keeps between the rename and sync. The
previously settled inode is still the one recorded at the last sync.
No field of the snapshot ticket changes during this interval. -/
def runPendingB (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (ρ : GName) (J old : Ino) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (B : BNames) (cur : Ino) (x : Nat) (e : Fs.LogEntry) (D : Data) (gd : Gen) (qo qg qs : Qp),
    runReceiptB γf (runLoanIdB B J cur D gd qo qg qs) ∗ Robust.dataRenName J old cur x e ∗
    runDefragB L g r B ρ old cur D gd qo qg qs)

instance runPendingB_timeless (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (ρ : GName) (J old : Ino) :
    Timeless (runPendingB L γf g r ρ J old) := by
  unfold runPendingB Robust.dataRenName nameCrash; infer_instance

omit package_sem Of [go.BasicIntoValInj] raftAsm in
theorem runPendingB_start (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (B : BNames) (ρ : GName)
    (J old cur : Ino) (x : Nat) (e : Fs.LogEntry) (D : Data) (gd : Gen) (qo qg qs : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ runPermitB γf ∗ Robust.dataRenName J old cur x e ∗ runDefragB L g r B ρ old cur D gd qo qg qs ==∗
      runPendingB L γf g r ρ J old ∗ runReceiptB γf (runLoanIdB B J cur D gd qo qg qs) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨Hp, Hname, Hrow⟩
  imod runPermitB_lend γf (runLoanIdB B J cur D gd qo qg qs) $$ Hp with ⟨Hp, Hcode⟩
  imodintro
  iframe Hcode
  iunfold runPendingB
  iexists B, cur, x, e, D, gd, qo, qg, qs
  iframe Hp Hname Hrow

omit package_sem Of [go.BasicIntoValInj] raftAsm in
/-- Snapshot rename rules out the loan using the free cell's permission.
Taking a snapshot ticket needs no such permission. -/
theorem runPendingB_exclude (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (ρ : GName) (J old : Ino) :
    runPermitB γf ∗ runPendingB L γf g r ρ J old ⊢ False := by
  unfold runPendingB
  iintro ⟨Hp, %B, %cur, %x, %e, %D, %gd, %qo, %qg, %qs, Hr, -⟩
  iapply runPermitB_excludes γf _ $$ [$Hp $Hr]

/-- Crash recovery needs only the member's half of the receipt. -/
theorem runPendingB_crash (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (ρ : GName) (J old : Ino) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗ runPendingB L γf g r ρ J old ⊢
      Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗ ∃ (cur : Ino) (hs : NamesH) (nl : Nat),
        ⌜CrashLeaves hs J go!"db" (durOldNew old cur) nl ∧ hs.cur !! go!"db" = some (.file cur)⌝ ∗
        osNames (L := atCtxD L) J (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
        commitLbOr L nl ∗ runFilesB L old cur (kbStageB c r.2.2.2 g.γb r.2.2.1) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runPendingB
  iintro ⟨Hk, %B, %cur, %x, %e, %D, %gd, %qo, %qg, %qs, -, Hn, Hrow⟩
  icases runDefragB_crashRow c L γf g r B ρ J old cur x e D gd qo qg qs $$ [$Hk $Hn $Hrow] with ⟨Hk, Hr⟩
  iframe Hk
  iexists cur
  iexact Hr

/-- At sync the two halves agree on the new file, image, generation,
names and fractions. Recover the same backend shares the caller lent. -/
theorem runPendingB_sync (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (B : BNames) (ρ : GName)
    (J old cur : Ino) (d : GoString) (q : Qp) (D : Data) (gd : Gen) (qo qg qs : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ runPendingB L γf g r ρ J old ∗ runReceiptB γf (runLoanIdB B J cur D gd qo qg qs) ∗
      nameAtFQJD (child d go!"db") q cur J ==∗
      runPermitB γf ∗ nameAtFQJ (child d go!"db") q cur J ∗ dghostVar B.opn (DFrac.own qo) false ∗
      genCur B.db qg none ∗ swpGen B.db qs D gd true ∗ Robust.dataDbName J cur ∗
      runFileB g r.2.1 r.1 cur r.2.2.1 r.2.2.2 (some ρ) ∗ runTokenB r.1 (some ρ) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runPendingB
  iintro ⟨⟨%B', %cur', %x, %e, %D', %gd', %qo', %qg', %qs', Hp, Hren, Hrow⟩, Hcode, Hn⟩
  imod runPermitB_return γf _ _ $$ [$Hcode $Hp] with ⟨%he, Hpermit⟩
  simp only [runLoanIdB, runNamesB, Prod.mk.injEq] at he
  obtain ⟨⟨-, ho, hg, hs⟩, -, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
  icases runDefragB_sync L g r B' ρ J old cur x e d q D gd qo qg qs
    $$ [$Hn $Hren $Hrow] with ⟨Hn, Ho, Hg, Hs, Hdb, Hfile, Htok⟩
  imodintro
  iframe Hpermit Hn Hdb Hfile Htok
  unfold genCur swpGen
  rw [ho, hg, hs]
  iframe Ho Hg Hs

/-- The three linear fields of a running member move together. A snapshot
can be taken while defrag is waiting for sync. Only the snapshot rename
changes rn and requires the cell's permission. -/
def runDbWindowB (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (R : Roots) (WLb : Nat → IProp GF) (J old : Ino) (hs : NamesH)
    (x : Option w64) (rn : Option Nat) (V : Option Data)
    (r : GName × Ino × Option Nat × GName) (owner : Option GName) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop((runIdleB γf ∗ runDbB c L g R WLb J old hs x rn V ∗
          runFileB g r.2.1 r.1 old r.2.2.1 r.2.2.2 owner ∗ runTokenB r.1 owner) ∨
        ∃ ρ : GName, ⌜owner = some ρ ∧ rn = none⌝ ∗ runPendingB L γf g r ρ J old)

section window
variable (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (R : Roots) (WLb : Nat → IProp GF) (J old : Ino) (hs : NamesH)
    (x : Option w64) (rn : Option Nat) (V : Option Data)
    (r : GName × Ino × Option Nat × GName) (owner : Option GName)

instance runDbWindowB_timeless [∀ j, Timeless (WLb j)] :
    Timeless (runDbWindowB c L γf g R WLb J old hs x rn V r owner) := by
  unfold runDbWindowB; infer_instance

omit package_sem [go.BasicIntoValInj] raftAsm in
theorem runDbWindowB_ticket (y : Option w64) (V' : Option Data) :
    runDbWindowB c L γf g R WLb J old hs x none V r owner =
    runDbWindowB c L γf g R WLb J old hs y none V' r owner := by
  cases x <;> cases y <;> rfl

omit package_sem [go.BasicIntoValInj] raftAsm in
theorem runDbWindowB_free :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    runIdleB γf ∗ runDbWindowB c L γf g R WLb J old hs x rn V r owner ⊢
      runPermitB γf ∗ runDbB c L g R WLb J old hs x rn V ∗
        runFileB g r.2.1 r.1 old r.2.2.1 r.2.2.2 owner ∗ runTokenB r.1 owner := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runDbWindowB
  iintro ⟨Hp, H⟩
  icases H with (⟨Hi, H⟩ | ⟨%ρ, -, Hw⟩)
  · iframe H
    iapply runPermitB_join γf $$ [$Hp $Hi]
  iexfalso
  iunfold runPendingB at Hw
  icases Hw with ⟨%B, %cur, %i, %e, %D, %gd, %qo, %qg, %qs, Hr, -⟩
  iapply runIdleB_exclude γf _ $$ [$Hp $Hr]

omit package_sem [go.BasicIntoValInj] raftAsm in
/-- Install a settled member after open, snapshot replacement or sync.
The returned half is the cell's permission for the next rename. -/
theorem runDbWindowB_settle :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    runPermitB γf ∗ runDbB c L g R WLb J old hs x rn V ∗
      runFileB g r.2.1 r.1 old r.2.2.1 r.2.2.2 owner ∗ runTokenB r.1 owner ⊢
      runIdleB γf ∗ runDbWindowB c L γf g R WLb J old hs x rn V r owner := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runDbWindowB
  iintro ⟨Hp, H⟩
  icases runPermitB_split γf $$ Hp with ⟨Hi, Hi'⟩
  isplitl [Hi]; · iexact Hi
  ileft; iframe Hi' H

omit package_sem [go.BasicIntoValInj] raftAsm in
/-- Put the logged rename in the member before closing its invariant.
The snapshot ticket x is independent of the choice of database inode. -/
theorem runDbWindowB_rename (B : BNames) (ρ : GName) (cur : Ino) (i : Nat) (e : Fs.LogEntry)
    (D : Data) (gd : Gen) (qo qg qs : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ runPermitB γf ∗ Robust.dataRenName J old cur i e ∗ runDefragB L g r B ρ old cur D gd qo qg qs ==∗
      runDbWindowB c L γf g R WLb J old hs x none V r (some ρ) ∗
      runReceiptB γf (runLoanIdB B J cur D gd qo qg qs) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  imod runPendingB_start L γf g r B ρ J old cur i e D gd qo qg qs $$ H with ⟨Hw, Hr⟩
  imodintro; iframe Hr
  iunfold runDbWindowB
  iright; iexists ρ; iframe Hw
  ipureintro; exact ⟨rfl, rfl⟩

/-- The receipt identifies the pending branch even after another thread
has taken a snapshot ticket. Sync settles the current history and returns
the exact caller shares. No pre-rename ticket value is needed. -/
theorem runDbWindowB_sync (B : BNames) (cur : Ino) (d : GoString) (q : Qp)
    (D : Data) (gd : Gen) (qo qg qs : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ runDbWindowB c L γf g R WLb J old hs x rn V r owner ∗
      runReceiptB γf (runLoanIdB B J cur D gd qo qg qs) ∗
      nameAtFQJD (child d go!"db") q cur J ==∗
      runIdleB γf ∗ nameAtFQJ (child d go!"db") q cur J ∗ dghostVar B.opn (DFrac.own qo) false ∗
      genCur B.db qg none ∗ swpGen B.db qs D gd true ∗
      ∃ (h : NamesH) (n : Nat),
        ⌜rn = none ∧ CrashLeaves h J go!"db" (durNamed cur) n ∧ h.cur !! go!"db" = some (.file cur)⌝ ∗
        commitLbOr L n ∗ runDbWindowB c L γf g R WLb J cur h x rn V r owner := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨Hw, Hr, Hname⟩
  iunfold runDbWindowB at Hw
  icases Hw with (⟨Hi, -⟩ | ⟨%ρ, %he, Hpending⟩)
  · iexfalso; iapply runIdleB_exclude γf _ $$ [$Hi $Hr]
  obtain ⟨rfl, rfl⟩ := he
  imod runPendingB_sync L γf g r B ρ J old cur d q D gd qo qg qs
    $$ [$Hpending $Hr $Hname] with ⟨Hp, Hname, Ho, Hg, Hs, Hdb, Hfile, Htok⟩
  iunfold Robust.dataDbName at Hdb
  icases Hdb with ⟨-, %h, Hn, Hdur⟩
  iunfold nameCrash at Hdur
  icases Hdur with ⟨%n, #Hlb, %hc⟩
  iunfold nameAtFQJ at Hname
  icases Hname with ⟨%R', %d', %b, %dq, %qc, %h', %hp, #Hinv, #Hsh, Hpath, Hcp, Hq⟩
  have hb := (snapCrash.child_inj (show NameOk go!"db" by unfold NameOk; decide) hp.2.1 hp.1).2
  subst b
  icases osNames_agree (L := atCtxD L) J (.only [go!"db"]) _ _ h h' $$ Hn Hq with %hh
  subst h'
  ihave Hdb : runDbB c L g R WLb J cur h x none V $$ [Hn]
  · cases x <;> iExactEq Hn <;> rfl
  icases runDbWindowB_settle c L γf g R WLb J cur h x none V r (some ρ)
    $$ [$Hp $Hdb $Hfile $Htok] with ⟨Hi, Hw⟩
  imodintro; iframe Hi Ho Hg Hs
  isplitl [Hpath Hcp Hq]
  · iunfold nameAtFQJ
    iexists R', d', go!"db", dq, qc, h
    iframe Hinv Hsh Hpath Hcp Hq
    ipureintro; exact hp
  iexists h, n; iframe Hw
  isplitr; · ipureintro; exact ⟨rfl, hc, hp.2.2.1⟩
  iunfold commitLbOr; iright; iexact Hlb

/-- Both crash paths use the same registry opening. Only the settled
path uses the old name history. During a swap the rename supplies its
own history and commit bound, even if the caller never returns. -/
theorem runDbWindowB_read (nl : Nat) (hc : CrashLeaves hs J go!"db" (durNamed old) nl)
    (hcur : hs.cur !! go!"db" = some (.file old)) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    Robust.dataReg g.γO (recSlotB c L γf g.γb) ∗ Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗
      runDbWindowB c L γf g R WLb J old hs x none V r owner ∗ commitLbOr L nl ⊢
    Robust.dataReg g.γO (recSlotB c L γf g.γb) ∗ Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗
      ∃ (cur : Ino) (h : NamesH) (n : Nat),
        ⌜CrashLeaves h J go!"db" (durOldNew old cur) n ∧ h.cur !! go!"db" = some (.file cur)⌝ ∗
        osNames (L := atCtxD L) J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗
        commitLbOr L n ∗ runFilesB L old cur (kbStageB c r.2.2.2 g.γb r.2.2.1) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runDbWindowB
  iintro ⟨Ho, Hk, Hw, Hlb⟩
  icases Hw with (⟨-, Hn, Hf, Ht⟩ | ⟨%ρ, -, Hp⟩)
  · icases runFileB_read c L γf g r.2.1 r.1 old r.2.2.1 r.2.2.2 owner
      $$ [$Ho $Hk $Hf $Ht] with ⟨Ho, Hk, Hci, Ht⟩
    iframe Ho Hk
    iexists old, hs, nl
    isplitr
    · ipureintro; exact ⟨crashLeaves_mono hc (fun _ hv => Or.inr hv), hcur⟩
    isplitl [Hn]
    · cases x <;> iExactEq Hn <;> rfl
    iframe Hlb
    iunfold runFilesB; ileft
    isplitr; · ipureintro; rfl
    iexists r.1; iframe Hci Ht
  iframe Ho
  iapply runPendingB_crash c L γf g r ρ J old $$ [$Hk $Hp]

end window

end mode
end Perennial.EtcdGrove.etcd_dist.Skel

/- The member's pending database rename and its receipt at sync or crash. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornDefrag
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornOpen

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend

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
  iprop((runDbB c L g R WLb J old hs x rn V ∗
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
    runPermitB γf ∗ runDbWindowB c L γf g R WLb J old hs x rn V r owner ⊢
      runPermitB γf ∗ runDbB c L g R WLb J old hs x rn V ∗
        runFileB g r.2.1 r.1 old r.2.2.1 r.2.2.2 owner ∗ runTokenB r.1 owner := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runDbWindowB
  iintro ⟨Hp, H⟩
  icases H with (H | ⟨%ρ, -, Hw⟩)
  · iframe Hp H
  iexfalso
  iapply runPendingB_exclude L γf g r ρ J old $$ [$Hp $Hw]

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
  icases Hw with (⟨Hn, Hf, Ht⟩ | ⟨%ρ, -, Hp⟩)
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

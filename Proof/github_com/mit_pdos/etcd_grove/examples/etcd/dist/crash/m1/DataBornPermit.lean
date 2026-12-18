/- The server cell's linear permission for a running member's database name. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornDefrag
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornOpen

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend

section permission
variable {GF : BundledGFunctors} [AllG GF]

/-- Everything needed to return the borrowed backend shares. The four
names identify the shares even if the full backend records differ. -/
abbrev RunLoanB := RunNamesB × Ino × Ino × Data × Gen × Qp × Qp × Qp

def runLoanIdB (γB : BNames) (J cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) : RunLoanB :=
  (runNamesB γB, J, cur, Dc, gd, qo, qg, qs)

/-- Use the member's floor name across backend replacements. The slot
name encodes the permission name, independently of the slot's contents. -/
def runPermPartB (γf : GName) (q : Qp) (a : Option RunLoanB) : IProp GF :=
  iprop(∃ p : GName, ⌜pinAtF γf p⌝ ∗ ghostVar (gqOf p) q a)

def runPermitB (γf : GName) : IProp GF := runPermPartB γf 1 none

def runReceiptB (γf : GName) (a : RunLoanB) : IProp GF :=
  runPermPartB γf (1 : Qp).half (some a)

instance runPermPartB_timeless (γf : GName) (q : Qp) (a : Option RunLoanB) :
    Timeless (runPermPartB (GF := GF) γf q a) := by
  unfold runPermPartB; infer_instance

instance runReceiptB_timeless (γf : GName) (a : RunLoanB) :
    Timeless (runReceiptB (GF := GF) γf a) := by
  unfold runReceiptB; infer_instance

/-- The floor and WAL pin allocation with one additional output for
the server cell. Neither the boot code nor the WAL pin changes shape. -/
theorem alloc_gnAtB_permit [GooseExts] (g : DataGB) (f0 : Nat) :
    ⊢ |==> ∃ γf : GName, ⌜gnAtB g γf⌝ ∗ monoNatAuthOwn (GF := GF) γf 1 f0 ∗
        monoNatLbOwn (GF := GF) γf f0 ∗ walPinPend (GF := GF) γf ∗ runPermitB (GF := GF) γf := by
  iintro
  imod ghostVar_alloc (GF := GF) (none : Option RunLoanB) with ⟨%γ, Hpermit⟩
  imod dghostVar_alloc_strong (GF := GF) (none : Option (GName × GName))
    (fun p => ∃ k, p = gnEnc γ k) (gnEnc_infinite γ) with ⟨%p, %hp, Hpend⟩
  imod mono_nat_own_alloc_strong (GF := GF) (fun γf => ∃ k, γf = gnEnc g.code (gnEnc p k)) f0
    (pinAtF_infinite_at g.code p) with ⟨%γf, %hgp, Hauth, #Hlb⟩
  obtain ⟨k, hk⟩ := hgp
  have hpin : pinAtF γf p := ⟨g.code, k, hk⟩
  ihave Hwal := walPinPend_of hpin $$ Hpend
  imodintro
  iexists γf
  iframe Hauth Hlb Hwal
  isplitr; · ipureintro; exact ⟨gnEnc p k, hk⟩
  unfold runPermitB runPermPartB
  iexists p
  isplitr; · ipureintro; exact hpin
  obtain ⟨j, rfl⟩ := hp
  rw [gqOf_gnEnc]
  iexact Hpermit

theorem runPermitB_lend (γf : GName) (a : RunLoanB) :
    ⊢ runPermitB (GF := GF) γf ==∗ runReceiptB γf a ∗ runReceiptB γf a := by
  unfold runPermitB runReceiptB runPermPartB
  iintro ⟨%p, %hp, Hg⟩
  imod ghostVar_update (some a) (gqOf p) _ $$ Hg with Hg
  icases (ghostVar_split_half _ 1 _).1 $$ Hg with ⟨H1, H2⟩
  imodintro
  isplitl [H1]
  · iexists p; iframe H1; ipureintro; exact hp
  iexists p; iframe H2; ipureintro; exact hp

theorem runPermitB_excludes [GooseExts] (γf : GName) (a : RunLoanB) :
    runPermitB (GF := GF) γf ∗ runReceiptB γf a ⊢ False := by
  unfold runPermitB runReceiptB runPermPartB
  iintro ⟨⟨%p, %hp, H1⟩, %p', %hp', H2⟩
  obtain rfl := pinAtF_uniq hp hp'
  ihave %he := ghostVar_agree (gqOf p) _ _ _ _ $$ H1 H2
  cases he

theorem runPermitB_return [GooseExts] (γf : GName) (a a' : RunLoanB) :
    ⊢ runReceiptB (GF := GF) γf a ∗ runReceiptB γf a' ==∗ ⌜a = a'⌝ ∗ runPermitB γf := by
  unfold runPermitB runReceiptB runPermPartB
  iintro ⟨⟨%p, %hp, H1⟩, %p', %hp', H2⟩
  obtain rfl := pinAtF_uniq hp hp'
  ihave %he := ghostVar_agree (gqOf p) _ _ _ _ $$ H1 H2
  obtain rfl := Option.some.inj he
  ihave Hg := (ghostVar_split_half (gqOf p) 1 _).2 $$ [$H1 $H2]
  imod ghostVar_update (none : Option RunLoanB) (gqOf p) _ $$ Hg with Hg
  imodintro
  isplitr; · ipureintro; rfl
  iexists p; iframe Hg; ipureintro; exact hp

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

end mode
end Perennial.EtcdGrove.etcd_dist.Skel

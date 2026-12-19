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

section window
variable (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (R : Roots) (WLb : Nat → IProp GF) (J old : Ino) (hs : NamesH)
    (x : Option w64) (rn : Option Nat) (V : Option Data)
    (r : GName × Ino × Option Nat × GName) (owner : Option GName)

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

end window

section member

variable (c : DataNU) (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γf : GName) (WLb : Nat → IProp GF) (n : Nat) (d : DA)
    (x : Option w64) (p : Option (Ino × NamesH)) (u : Nat)
    (r : GName × Ino × Option Nat × GName) (logged : Bool) (owner : Option GName)

omit package_sem [go.BasicIntoValInj] raftAsm in
/-- The caller has the cell half. Recover the settled row for snapshot rename. -/
theorem dataBodyB_free :
    runIdleB γf ∗ dataBodyB c eqD L γf g WLb n d (.running x p u r logged owner) true ⊢
      runPermitB γf ∗ dataBodyB c eqD L γf g WLb n d (.running x p u r logged owner) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  simp only [dataBodyB]
  iintro ⟨Hp, %hpr, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hf,
    HpR, Hcpy, H1, H2, H3, Hcd, Htd, Hcm, Hmr, Hsc, Hw, Hl, Hps, Hrest⟩, Hsn, Hfl⟩
  icases runDbWindowB_free c L γf g R WLb js i0 hs x d.ren (renImageB d.ren d.snaps)
    (γt, r.2.1, d.prov, γc) owner
    $$ [$Hp $Hw] with ⟨Hp, Hn, Hf, Ht⟩
  iframe Hp Hsn Hfl
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i0, hd, hm, hs, γt, γk, γl, γh, γc, nl
  iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hl Hps Hrest Hn Hf Ht
  ipureintro; exact hf

omit package_sem [go.BasicIntoValInj] raftAsm in
theorem dataRepB_free (γd key : GName) :
    let V := ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.running x p u r logged owner)
    V ∗ runIdleB γf ∗ dataRepB c eqD L g γd γf WLb (defrag := some key) (live := false) ⊢
      V ∗ runKeyB key (BornPh.running x p u r logged owner) ∗ runPermitB γf ∗ dataRepB c eqD L g γd γf WLb (live := false) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro V
  unfold dataRepB V
  iintro ⟨Hv, Hp, %d0, Hd, Hl1, Hl2, Hpv, Hrow, %n0, Hn, Hpf, %ph, Hv', Htr, Hkey, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %he
  subst ph
  icases dataBodyB_free c eqD L g γf WLb n0 d0 x p u r logged owner $$ [$Hp $Hb] with ⟨Hp, Hb⟩
  iframe Hv Hkey Hp
  iexists d0; iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n0; iframe Hn Hpf
  iexists (BornPh.running x p u r logged owner)
  iframe Hv' Htr Hb

omit package_sem [go.BasicIntoValInj] raftAsm in
/-- Put the member half beside the file and pass the other half to the cell. -/
theorem dataBodyB_settle :
    runPermitB γf ∗ dataBodyB c eqD L γf g WLb n d (.running x p u r logged owner) ⊢
      runIdleB γf ∗ dataBodyB c eqD L γf g WLb n d (.running x p u r logged owner) true := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  simp only [dataBodyB]
  iintro ⟨Hp, %hpr, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hf,
    HpR, Hcpy, H1, H2, H3, Hcd, Htd, Hcm, Hmr, Hsc, Hn, Hl, Hf, Hps, Ht, Hrest⟩, Hsn, Hfl⟩
  icases runDbWindowB_settle c L γf g R WLb js i0 hs x d.ren (renImageB d.ren d.snaps)
    (γt, r.2.1, d.prov, γc) owner
    $$ [$Hp $Hn $Hf $Ht] with ⟨Hp, Hw⟩
  iframe Hp Hsn Hfl
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i0, hd, hm, hs, γt, γk, γl, γh, γc, nl
  iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hl Hps Hrest Hw
  ipureintro; exact hf

omit package_sem [go.BasicIntoValInj] raftAsm in
theorem dataRepB_settle (γd key : GName) :
    let V := ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.running x p u r logged owner)
    V ∗ runKeyB key (BornPh.running x p u r logged owner) ∗ runPermitB γf ∗ dataRepB c eqD L g γd γf WLb (live := false) ⊢
      V ∗ runIdleB γf ∗ dataRepB c eqD L g γd γf WLb (defrag := some key) (live := false) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro V
  unfold dataRepB V
  iintro ⟨Hv, Hkey, Hp, %d0, Hd, Hl1, Hl2, Hpv, Hrow, %n0, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %he
  subst ph
  icases dataBodyB_settle c eqD L g γf WLb n0 d0 x p u r logged owner $$ [$Hp $Hb] with ⟨Hp, Hb⟩
  iframe Hv Hp
  iexists d0; iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n0; iframe Hn Hpf
  iexists (BornPh.running x p u r logged owner)
  iframe Hv' Htr
  isplitl [Hkey]; · iexact Hkey
  iexact Hb

/-- The write lock excludes a concurrent loan. The identity in its
half may initially be existential, since the second half is in the store. -/
def bornWriteB (γf : GName) (key : Option GName) : IProp GF :=
  match key with
  | none => iprop(emp)
  | some k => iprop(∃ ph : BornPh, runKeyB k ph ∗ runIdleB γf)

/-- The legacy caller does not carry a cell. -/
abbrev withBornWriteB (γf : GName) (key : Option GName) (P : IProp GF) : IProp GF :=
  match key with
  | none => P
  | some k => iprop(P ∗ bornWriteB γf (some k))

theorem withBornWriteB_sep (γf : GName) (key : Option GName) (P : IProp GF) :
    withBornWriteB γf key P ⊣⊢ P ∗ bornWriteB γf key := by
  cases key
  · simp only [withBornWriteB, bornWriteB]
    constructor
    · iintro HP; iframe HP
    · iintro ⟨HP, -⟩; iexact HP
  · simp only [withBornWriteB]
    constructor <;> iintro H <;> iexact H

omit package_sem [go.BasicIntoValInj] raftAsm in
/-- While holding the writer lock we can use a settled transition,
then publish whatever running writer that transition actually installed. -/
theorem dataRepB_writeCore (γd : GName) (key : Option GName) :
    let V := fun (ph : BornPh) => ghostVar (GF := GF) g.γv (1 : Qp).half ph
    let Rep := fun k => dataRepB c eqD L g γd γf WLb (defrag := k) (live := false)
    V (.running x p u r logged owner) ∗ bornWriteB γf key ∗ Rep key ⊢
    V (.running x p u r logged owner) ∗ Rep none ∗
      ∀ (x' : Option w64) (p' : Option (Ino × NamesH)) (u' : Nat)
        (r' : GName × Ino × Option Nat × GName) (l : Bool) (o : Option GName),
        V (.running x' p' u' r' l o) -∗ Rep none ==∗
          V (.running x' p' u' r' l o) ∗ bornWriteB γf key ∗ Rep key := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro V Rep
  unfold V Rep
  cases key
  · iintro ⟨Hv, Hf, Hr⟩
    isplitl [Hv]; · iexact Hv
    isplitl [Hr]; · iexact Hr
    iintro %x' %p' %u' %r' %l %o Hv Hr
    imodintro; iframe Hv Hf Hr
  case some k =>
    simp only [bornWriteB]
    iintro ⟨Hv, ⟨%ph, Hkey, Hp⟩, Hr⟩
    icases dataRepB_free c eqD L g γf WLb x p u r logged owner γd k
      $$ [$Hv $Hp $Hr] with ⟨Hv, Hkey', Hp, Hr⟩
    isplitl [Hv]; · iexact Hv
    isplitl [Hr]; · iexact Hr
    iintro %x' %p' %u' %r' %l %o Hv Hr
    iunfold runKeyB at Hkey Hkey'
    imod ghostVar_update_halves (BornPh.running x' p' u' r' l o).writer k _ _ $$ Hkey Hkey' with ⟨Hkey, Hkey'⟩
    icases dataRepB_settle c eqD L g γf WLb x' p' u' r' l o γd k
      $$ [$Hv Hkey' $Hp $Hr] with ⟨Hv, Hp, Hr⟩
    · iExactEq Hkey'; rfl
    imodintro; iframe Hv Hr
    iexists (BornPh.running x' p' u' r' l o)
    iframe Hp
    iExactEq Hkey; rfl

/-- During a settled transition, preserve the unspent one-shot for
legacy callers and the fixed publication key for the live server. -/
def bornGateB (g : DataGB) : Option GName → IProp GF
  | none => bornMarkB g none
  | some _ => iprop(emp)

omit package_sem [go.BasicIntoValInj] raftAsm in
theorem dataRepB_open_view (γd : GName) (key : Option GName) :
    let V := fun k => ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.running x p u r logged owner k);
    ⊢ V key ∗ dataRepB c eqD L g γd γf WLb (defrag := key) ==∗
      V none ∗ bornGateB g key ∗ dataRepB c eqD L g γd γf WLb (defrag := key) (live := false) := by
  intro V
  unfold V dataRepB
  iintro ⟨Hv, %d0, Hd, Hl1, Hl2, Hpv, Hrow, %n0, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %he
  subst ph
  imod ghostVar_update_halves (BornPh.running x p u r logged owner) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro; iframe Hv
  ihave Htr : iprop(bornGateB g key ∗ takeRowB g γf WLb x) $$ [Htr]
  · cases key <;> isimp only [bornTakeRowB, BornPh.inst, BornPh.mode] at Htr
    · icases Htr with ⟨Ht, Hgate⟩; isimp only [bornGateB]; iframe Hgate Ht
    icases Htr with ⟨Ht, -⟩; isimp only [bornGateB]; iframe Ht
  icases Htr with ⟨Hg, Ht⟩
  iframe Hg
  iexists d0; iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n0; iframe Hn Hpf
  iexists (BornPh.running x p u r logged owner)
  iframe Hv'
  isplitl [Ht]; · cases key <;> iExactEq Ht <;> rfl
  cases key <;> iExactEq Hb <;> rfl

omit package_sem [go.BasicIntoValInj] raftAsm in
theorem dataRepB_close_view (γd : GName) (key : Option GName) :
    let V := fun k => ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.running x p u r logged owner k);
    ⊢ V none ∗ bornGateB g key ∗ dataRepB c eqD L g γd γf WLb (defrag := key) (live := false) ==∗
      V key ∗ dataRepB c eqD L g γd γf WLb (defrag := key) := by
  intro V
  unfold V dataRepB
  iintro ⟨Hv, Hg, %d0, Hd, Hl1, Hl2, Hpv, Hrow, %n0, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %he
  subst ph
  imod ghostVar_update_halves (BornPh.running x p u r logged owner key) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro; iframe Hv
  iexists d0; iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n0; iframe Hn Hpf
  iexists (BornPh.running x p u r logged owner key)
  iframe Hv'
  isplitl [Htr Hg]
  · cases key <;> isimp only [bornTakeRowB, BornPh.inst, BornPh.mode] <;>
      isimp only [bornTakeRowB, BornPh.inst] at Htr <;> iframe Htr
    · iExactEq Hg; rfl
  cases key <;> iExactEq Hb <;> rfl

omit package_sem [go.BasicIntoValInj] raftAsm in
/-- A writer with both halves may expose the settled transition, then
restore the active view before the member invariant closes. -/
theorem dataRepB_write (γd : GName) (key : Option GName) :
    let V := fun (ph : BornPh) => ghostVar (GF := GF) g.γv (1 : Qp).half ph;
    let Rep := dataRepB c eqD L g γd γf WLb (defrag := key);
    let Raw := dataRepB c eqD L g γd γf WLb (live := false);
    ⊢ V (.running x p u r logged owner key) ∗ bornWriteB γf key ∗ Rep ==∗
    V (.running x p u r logged owner) ∗ Raw ∗
      ∀ (x' : Option w64) (p' : Option (Ino × NamesH)) (u' : Nat)
        (r' : GName × Ino × Option Nat × GName) (l : Bool) (o : Option GName),
        V (.running x' p' u' r' l o) -∗ Raw ==∗
          V (.running x' p' u' r' l o key) ∗ bornWriteB γf key ∗ Rep := by
  intro V Rep Raw
  unfold V Rep Raw
  iintro ⟨Hv, Hf, Hr⟩
  imod dataRepB_open_view c eqD L g γf WLb x p u r logged owner γd key
    $$ [$Hv $Hr] with ⟨Hv, Hg, Hr⟩
  icases dataRepB_writeCore c eqD L g γf WLb x p u r logged owner γd key
    $$ [$Hv $Hf $Hr] with ⟨Hv, Hr, Hclose⟩
  imodintro
  isplitl [Hv]; · iExactEq Hv; rfl
  isplitl [Hr]; · iExactEq Hr; rfl
  iintro %x' %p' %u' %r' %l %o Hv Hr
  imod Hclose $$ %x' %p' %u' %r' %l %o Hv Hr with ⟨Hv, Hf, Hr⟩
  imod dataRepB_close_view c eqD L g γf WLb x' p' u' r' l o γd key
    $$ [$Hv $Hg $Hr] with ⟨Hv, Hr⟩
  imodintro; iframe Hf
  isplitl [Hv]; · iExactEq Hv; rfl
  iExactEq Hr; rfl

end member

end mode
end Perennial.EtcdGrove.etcd_dist.Skel

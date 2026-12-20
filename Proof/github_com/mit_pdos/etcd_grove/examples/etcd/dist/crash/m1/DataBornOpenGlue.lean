/- I-B, I-F, I-S. Opening the database of a born store. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornOpenLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRemove
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBackendFS
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Robust (dataBkPath)

section
variable [GooseExts]

/-- I-F. A create can lose its directory entry only at the initial stage.
Reopening a file preserves its settled name at the old commit bound. -/
theorem dbPendB_open (js : Ino) (hs : NamesH) (nl n : Nat) (oc : Option (Nat × Nat × Ino)) (i : Ino)
    (hset : settledLb js hs nl) (hcr : crIno go!"db" hs oc i)
    (hnew : ∀ x s j, oc = some (x, s, j) → hs.cur !! go!"db" = none)
    (odb : Option backend.Data) (hzero : hs.cur !! go!"db" = none → n = 0 ∧ odb = none) :
    (crOutHA js hs oc).cur !! go!"db" = some (.file i) ∧
      dbPendB js (crOutHA js hs oc) nl (some i) (n = 0 ∧ odb = none) := by
  rcases oc with _ | ⟨x, s, j⟩
  · refine ⟨hcr, fun K hK => Or.inl ?_⟩
    exact (hset K hK go!"db").trans hcr
  · change i = j at hcr
    subst j
    refine ⟨crOutHA_cur_db js hs x s i, ?_⟩
    have he := hnew x s i rfl
    intro K hK
    rcases crOutHA_valAfter_db js hs (some (x,s,i)) K with hold | ⟨x', s', i', h, hval⟩
    · exact Or.inr ⟨hzero he, hold.trans ((hset K
        (fun y e E hm hy => hK y e E (crOutHA_ents js hs (some (x,s,i)) _ hm) hy) _).trans he)⟩
    · cases h
      exact Or.inl hval

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- I-B, I-S. The rest payload and the file's certificate give the stage
payload without raising the stage. Keep the old payload for abort. -/
theorem bornOpen_payload (c : DataNU) (γb γc : GName) (p : Option Nat) (D : backend.Data) (n : Nat) :
    ⊢ dsKB (GF := GF) c.γ p D D -∗ dbCertP c.γ (n < 3) p D -∗
      (⌜preCreateB D⌝ ∨ bootClosed γb) -∗ monoNatAuthOwn γb (1 : Qp).half n -∗
      monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) -∗
      dsKB c.γ p D D ∗ kbStageB c γc γb p D D ∗ monoNatLbOwn γc (uint.nat (metaIdx D)) := by
  iintro H #Hcert Hp Hn Hc
  ihave %hpre : ⌜n = 0 → preCreateB D ∧ preCreateB D⌝ $$ [Hp Hn]
  · icases Hp with (%h | #Hclosed)
    · ipureintro; exact fun _ => ⟨h,h⟩
    · iunfold bootClosed at Hclosed
      icases monoNatLbOwn_valid γb (1 : Qp).half n 3 $$ Hn Hclosed with %hle
      ipureintro; omega
  ihave #Hlb := monoNatLbOwn_get γc 1 (uint.nat (metaIdx D)) $$ Hc
  iunfold dsKB at H
  icases H with ⟨%C, #Hcl, %hi, #Hl, #Hr, #Hnr⟩
  isplitr
  · iunfold dsKB; iexists C; iframe Hcl Hl Hnr; ipureintro; exact hi
  iframe Hlb
  iunfold kbStageB
  iexists n
  iframe Hn Hc
  isplitl
  · iunfold dsKBP; iexists C; iframe Hcl Hcert
    isplitr; · ipureintro; exact hi
    iintro %hne; exact absurd rfl hne
  ipureintro; exact hpre

/-- I-B. On abort the stage may be hidden inside the returned payload.
The store's retained half fixes it to the original stage. -/
theorem bornOpen_abort (c : DataNU) (γb γc : GName) (p : Option Nat) (D : backend.Data) (n : Nat) :
    ⊢ monoNatAuthOwn (GF := GF) γb (1 : Qp).half n -∗ kbStageB c γc γb p D D -∗
      monoNatAuthOwn γb (1 : Qp).half n ∗ monoNatAuthOwn γb (1 : Qp).half n ∗
      monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) := by
  iintro Hs Hkb
  iunfold kbStageB at Hkb
  icases Hkb with ⟨%k, Hc, -, -, Hcap⟩
  ihave %hag := monoNatAuthOwn_agree γb _ _ k n $$ Hc Hs
  obtain ⟨-, rfl⟩ := hag
  iframe Hs Hc Hcap

/-- I-S. (codex-1 #92 7681996502, WAL lead 82) At the open's commit the shared floor `f` stays where it is: the ceiling
row at the opened file's index `a` from `f ≤ a` and the cap receipt at `a`, which the `ropen` arm keeps as its opening
receipt (on the cap `γc`, not on the floor). No positive-WAL witness is needed (the torn hard open commits beside a WAL
with no record). (I-S; codex-1 #92 7682113143, WAL lead 88) Past the boot (`3 ≤ n`: a restart's open, beside the boot
WAL's synced record, `floorNz γf`) the open raises the floor to `a` and keeps its receipt on `γf`. -/
theorem bornOpen_floor (γf γc : GName) (f a n : Nat) (h : f ≤ a) :
    ⊢ floorAuth (GF := GF) γf f -∗ monoNatLbOwn γc a -∗ □ (⌜3 ≤ n⌝ → floorNz (GF := GF) γf) ==∗
      floorCeilB γf γc a ∗ monoNatLbOwn γc a ∗ □ (⌜3 ≤ n⌝ → monoNatLbOwn γf a) := by
  iintro Hf #Ha #Hnz3
  by_cases h3 : 3 ≤ n
  · ihave #Hnz := Hnz3 $$ %h3
    iunfold floorAuth at Hf
    icases Hf with ⟨Hf, -⟩
    imod (mono_nat_own_update (GF := GF) (γ := γf) a h) $$ Hf with ⟨Hf, #Hlb⟩
    imodintro
    iframe Ha
    isplitl [Hf]
    · iunfold floorCeilB; iexists a
      iunfold floorAuth
      iframe Hf Ha
      isplitl
      · iintro !> %_; iexact Hnz
      · ipureintro; exact Nat.le_refl _
    · iintro !> %_; iexact Hlb
  · ihave #Hf0 := monoNatLbOwn_le f h $$ Ha
    imodintro
    iframe Ha
    isplitl [Hf]
    · iunfold floorCeilB; iexists f; iframe Hf Hf0
      ipureintro; exact h
    · iintro !> %h3'; exact absurd h3' h3

end
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD)

section glue
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
theorem dataBN_sub_openMaskB (p : GoString) :
    (↑dataBN : CoPset) ⊆ (((⊤ : CoPset) \ ↑(dbNs p)) \ ↑Fs.osN) \ ↑Fs.osShN := by
  have h0 : (↑dataBN : CoPset) ## ↑(dbNs p) := by
    unfold dataBN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 : (↑dataBN : CoPset) ## ↑Fs.osN := by unfold dataBN Fs.osN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑dataBN : CoPset) ## ↑Fs.osShN := by unfold dataBN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h0 q ⟨hq, hn⟩⟩, fun hn => h1 q ⟨hq, hn⟩⟩,
    fun hn => h2 q ⟨hq, hn⟩⟩

theorem dataHNB_sub_openMaskB (p : GoString) :
    (↑dataHNB : CoPset) ⊆ ((((⊤ : CoPset) \ ↑(dbNs p)) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataBN := by
  have h0 : (↑dataHNB : CoPset) ## ↑(dbNs p) := by
    unfold dataHNB dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 : (↑dataHNB : CoPset) ## ↑Fs.osN := by unfold dataHNB Fs.osN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑dataHNB : CoPset) ## ↑Fs.osShN := by unfold dataHNB Fs.osShN; exact ndot_ne_disjoint nroot (by decide)
  have h3 := dataBN_dataHNB
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h0 q ⟨hq, hn⟩⟩, fun hn => h1 q ⟨hq, hn⟩⟩,
    fun hn => h2 q ⟨hq, hn⟩⟩, fun hn => h3 q ⟨hn, hq⟩⟩

/-- (D3-11) **The client's mask lies below the open's update mask**: `dataMB` leaves out every backend's namespace
(`dbNs p` is below `etcdBackendDb`), so the client's update is committed inside the crash-mode `Open`'s commit. -/
theorem dataMB_sub_openB (p : GoString) :
    dataMB ⊆ ((((⊤ : CoPset) \ ↑(dbNs p)) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataBN := by
  intro q hq
  obtain ⟨hq1, hdb⟩ := Iris.Std.LawfulSet.mem_diff.1 hq
  obtain ⟨hq2, hdn⟩ := Iris.Std.LawfulSet.mem_diff.1 hq1
  obtain ⟨hq3, hsh⟩ := Iris.Std.LawfulSet.mem_diff.1 hq2
  obtain ⟨-, hos⟩ := Iris.Std.LawfulSet.mem_diff.1 hq3
  have hsub : (↑(dbNs p) : CoPset) ⊆ ↑(ndot nroot "etcdBackendDb") := by
    unfold dbNs; exact nclose_subseteq _ _
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => hdb (hsub q hn)⟩, hos⟩, hsh⟩, hdn⟩

/-- I-F, I-B. Publish the actual recovery handle at the file selected by the open. -/
theorem bornOpen_slot (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (L : GooseLocalGS GF) (g : DataGB) (γf : GName) (WLb : Nat → IProp GF)
    (i : Ino) (p : Option Nat) (D : backend.Data) (γo γc : GName)
    (owner : Option GName) (path : GoString) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataHandB c img L γf WLb g -∗ £ 1 -∗
      recSlotB c L γf g.γb (owner, i, D, γo, p, γc)
      ={((((⊤ : CoPset) \ ↑(dbNs path)) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataBN}=∗
      Robust.dataPinK g.γO (owner, i, D, γo, p, γc) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hhand Hlc #Hrec
  iunfold dataHandB at Hhand
  icases Hhand with ⟨-, #Hinv⟩
  imod inv_acc (dataHNB_sub_openMaskB path) $$ Hinv with ⟨Hrb, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hrb with Hrb
  iunfold dataHBB at Hrb
  icases Hrb with ⟨Hi, Ho, Hk, Hs⟩
  imod Robust.dataReg_add g.γO (recSlotB c L γf g.γb) (owner, i, D, γo, p, γc) $$ [Ho] with ⟨Ho, #Hpin⟩
  · iframe Ho
    iexact Hrec
  imod Hclose $$ [Hi Ho Hk Hs] with -
  · inext; iunfold dataHBB; iframe Hi Ho Hk Hs
  imodintro
  iexact Hpin

theorem bornOpen_record (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (L : GooseLocalGS GF) (g : DataGB) (γf : GName) (WLb : Nat → IProp GF)
    (i : Ino) (p : Option Nat) (D : backend.Data) (γo γc : GName)
    (Out : backend.Data → IProp GF) (gic gout : GName) (path : GoString)
    (P : BParams) (W Pk : BNames → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataHandB c img L γf WLb g -∗ £ 1 -∗
      bkRecAt i D (kbStageB c γc g.γb p) (kbStageIC c g.γb) Out gic gout γo (gqOf γo) P W Pk
      ={((((⊤ : CoPset) \ ↑(dbNs path)) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataBN}=∗
      Robust.dataPinK g.γO ((none : Option GName), i, D, γo, p, γc) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hhand Hlc #Hrec
  iapply bornOpen_slot c img L g γf WLb i p D γo γc none path $$ Hhand Hlc []
  isimp only [recSlotB]
  iunfold recHB
  iexists Out, gic, gout, P, W, Pk
  iexact Hrec

/-- I-B. At the replacement file's open commit the directory is already
running. Register the record at the same mask and retain a credit to
follow its eventual handover, without reopening the snapshot directory. -/
theorem bornOpen_runPin (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (L : GooseLocalGS GF) (g : DataGB) (γf : GName) (WLb : Nat → IProp GF)
    (i : Ino) (p : Option Nat) (D : backend.Data) (γo γc : GName)
    (Out : backend.Data → IProp GF) (gic gout : GName) (path : GoString)
    (P : BParams) (W Pk : BNames → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataHandB c img L γf WLb g -∗ £ 1 -∗ £ 1 -∗
      bkRecAt i D (kbStageB c γc g.γb p) (kbStageIC c g.γb) Out gic gout γo (gqOf γo) P W Pk
      ={((((⊤ : CoPset) \ ↑(dbNs path)) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataBN}=∗
      runPinB g γo i p γc := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hhand Hlc Hextra #Hrec
  imod bornOpen_record c img L g γf WLb i p D γo γc Out gic gout path P W Pk
    $$ Hhand Hlc Hrec with #Hpin
  imodintro
  iunfold runPinB
  iright
  iexists D
  iframe Hpin Hextra

/-- I-B, I-L. The live replacement deposits the new writer's right and
the pin for its guarded payload in the directory at open commit. -/
theorem bornOpen_livePin (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (L : GooseLocalGS GF) (g : DataGB) (γf : GName) (WLb : Nat → IProp GF)
    (i : Ino) (p : Option Nat) (D : backend.Data) (γo γc : GName)
    (ρ : GName) (A : IProp GF) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout : GName) (path : GoString)
    (P : BParams) (W Pk : BNames → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataHandB c img L γf WLb g -∗ £ 1 -∗ £ 1 -∗
      srvLive ρ -∗
      bkRecAt i D (fun Dl Dn => iprop(srvRetired ρ ∨ A ∗ kbStageB c γc g.γb p Dl Dn))
        IC Out gic gout γo (gqOf γo) P W Pk
      ={((((⊤ : CoPset) \ ↑(dbNs path)) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataBN}=∗
      runPinB g γo i p γc (some ρ) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hhand Hlc Hextra Hl #Hrec
  imod bornOpen_slot c img L g γf WLb i p D γo γc (some ρ) path $$ Hhand Hlc [] with #Hpin
  · isimp only [recSlotB]
    iexists A, IC, Out, gic, gout, P, W, Pk, kbStageB c γc g.γb p
    isplitr; · ipureintro; intro _ _; exact .rfl
    iexact Hrec
  imodintro
  isimp only [runPinB]
  iframe Hl
  iexists D
  iframe Hpin Hextra

/-- I-B, I-F. Lend exactly the open's file payload. The empty-file case gets its
certificate from the fresh client's tie. Existing files retain the rest guard. -/
theorem bornOpen_file (c : DataNU) (L : GooseLocalGS GF) (d : DA) (n : Nat)
    (hs : NamesH) (D : backend.Data)
    (hD : d.db = some D ∨ (d.db = none ∧ D = ∅)) (hz : d.db = none → n = 0) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dbRowP c (n < 3) L hs d -∗ dsKB c.γ d.prov D D -∗
      ⌜hs.cur !! go!"db" = none ↔ d.db = none⌝ ∗
      bbolt.openFileC hs go!"db" D ∗ dbCertP c.γ (n < 3) d.prov D ∗ dsKB c.γ d.prov D D ∗
      (bbolt.openFileC hs go!"db" D -∗ dbRowP c (n < 3) L hs d) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hrow Hds
  iunfold dbRowP at Hrow
  iunfold dbRowP
  rcases hD with h | ⟨h, rfl⟩
  · isimp only [h, orow_some] at Hrow
    icases Hrow with ⟨%i, %hi, Hfile, #Hcert⟩
    simp only [h, orow_some, bbolt.openFileC, hi]
    iframe Hfile Hcert Hds
    isplitr
    · ipureintro; simp
    iintro Hfile
    iexists i
    iframe Hfile
    ipureintro; rfl
  · isimp only [h, orow_none] at Hrow
    icases Hrow with %hi
    have hn : n < 3 := by rw [hz h]; decide
    simp only [h, orow_none, bbolt.openFileC, hi]
    iunfold dsKB at Hds
    icases Hds with ⟨%C, #Hcl, %hp, #Hcert, -, #Hnr⟩
    isplitr; · ipureintro; simp
    isplitr; · ipureintro; trivial
    isplitr; · iapply (dbCertP_true c.γ hn d.prov ∅).2 $$ Hcert
    isplitr
    · iunfold dsKB; iexists C; iframe Hcl Hcert Hnr; ipureintro; exact hp
    iintro -
    ipureintro; trivial

/-- I-B, I-F. Split the rest directory once. The same resources either roll
back, or become the live open row at the actual inode and durable name. -/
theorem bornOpen_spine (c : DataNU) (eqD : backend.Data → backend.Data → Prop)
    (L : GooseLocalGS GF) (g : DataGB) (γf : GName) (WLb : Nat → IProp GF)
    (d : DA) (n : Nat) (js : Ino) (hs : NamesH) (D : backend.Data) (γo γc : GName)
    (hD : d.db = some D ∨ (d.db = none ∧ D = ∅)) (hz : d.db = none → n = 0)
    (hn0 : n = 0 → metaIdx D = W64 0) (hn1 : n = 1 → ¬ bkPreImageU D) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let rest := restCB c eqD (n < 3) (bornWin (some (js, hs, hs)) n) (rmLiveB γf WLb) L g.γR g.γM d;
    ⊢ rest -∗ dsKB c.γ d.prov D D -∗
      osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
      bbolt.openFileC hs go!"db" D ∗ dbCertP c.γ (n < 3) d.prov D ∗ dsKB c.γ d.prov D D ∗
      ((osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs -∗
        bbolt.openFileC hs go!"db" D -∗ rest) ∧
       (∀ (oc : Option (Nat × Nat × Ino)) (i : Ino), ⌜crIno go!"db" hs oc i⌝ -∗
        crOut js (.only [go!"db"]) go!"db" hs (DFrac.own (1 : Qp).half) oc -∗
        Robust.dataPinK g.γO ((none : Option GName), i, D, γo, d.prov, γc) -∗ tokQ γo -∗ £ 1 -∗ £ 1 -∗ £ 1 -∗
        monoNatLbOwn γc (uint.nat (metaIdx D)) -∗ □ (⌜3 ≤ n⌝ → monoNatLbOwn γf (uint.nat (metaIdx D))) -∗
        floorCeilB γf γc (uint.nat (metaIdx D)) -∗
        dataBodyB c eqD L γf g WLb n {d with db := some D} (.ropen js γo γc d.db))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  dsimp only
  iintro H Hds
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  rcases os with _ | s
  · isimp only [orow_none] at Hos
    icases Hos with ⟨%hME, -⟩
    exact absurd (hME.2.2 (js, hs)) bornWin_some_none
  isimp only [orow_some] at Hos
  icases Hos with ⟨%u, %nl, ⟨%hW, %hss⟩, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
  obtain ⟨rfl, rfl, -⟩ := bornWin_some_eq hW
  iunfold rmWinRow at Hdbn
  isimp only [orow_some] at Hdbn
  icases Hdbn with ⟨%hr, Hh⟩
  icases bornOpen_file c L d n hs D hD hz $$ Hdbr Hds with ⟨%habs, Hfile, #Hcert, Hds, Hback⟩
  isplitl [Hh]; · iExactEq Hh; rfl
  isplitl [Hfile]; · iexact Hfile
  isplitr; · iexact Hcert
  isplitl [Hds]; · iexact Hds
  isplit
  · iintro Hh Hfile
    ihave Hdbr := Hback $$ Hfile
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, om, some (js,hs), M, E
    iframe HpR HpM Hl0 Hl1 Hroot
    isplitr; · ipureintro; exact hf
    isimp only [orow_some]
    iexists some hs, nl
    iframe Hcl Hsp Hsc Hdbr Hraw
    isplitr; · ipureintro; exact ⟨hW, hss⟩
    iunfold rmWinRow
    isimp only [orow_some]
    isplitr; · ipureintro; exact hr
    iExactEq Hh; rfl
  · iintro %oc %i %hcr Hout #Hpin Htok H1 H2 H3 #Hlb #Hlf Hfloor
    icases crOut_dbU js hs _ oc $$ Hout with ⟨%hnew, Hn⟩
    obtain ⟨hcur, hpend⟩ := dbPendB_open js hs nl n oc i hss hcr hnew d.db (fun h => ⟨hz (habs.mp h), habs.mp h⟩)
    rcases om with _ | ⟨jm,hm⟩
    · exact absurd (hf.2.1 rfl) (by simp)
    isimp only [orow_some, probeAt_none, linkAt_none, snapOf_none, lvlRow_some] at Hl0 Hl1
    icases Hl0 with ⟨%htop, Hjd, Htd, #Hsd, Hcopy, -⟩
    icases Hl1 with ⟨-, Hjm, Htm, #Hsm, -⟩
    ihave #Hpins : ([∗map] k ↦ V ∈ M, imgPinB (GF := GF) g k V) $$ []
    · iapply (BigSepM.bigSepM_forall (Φ := fun k V => imgPinB (GF := GF) g k V)).2
      iintro %k %V %hmV
      iunfold imgPinB; ileft; iexists M; iframe HpM; ipureintro; exact hmV
    ihave Hroot' : dataRootCB c L R $$ [Hroot]
    · iunfold dataRootCBw at Hroot
      isimp only [orow_some] at Hroot
      icases Hroot with ⟨%a, Ha, #Hsp0⟩
      iunfold dataRootCB; iexists a; iframe Ha; iright; iexists js; iexact Hsp0
    simp only [dataBodyB]
    isplitr; · ipureintro; exact hpr
    iexists R, jd, jm, js, i, hd, hm, crOutHA js hs oc, D, M, E, γo, γc, nl
    isplitr
    · ipureintro; exact ⟨hf.1, htop, hpend, rfl, hcur, hf.2.2.2.1, rfl, rfl, rfl, hn0, hn1⟩
    iframe HpR Hpins Hcopy Hsd Hsm Hsp Hjd Htd Hjm Htm Hsc Hn Hcl Hpin Htok H1 H2 H3 Hraw Hfloor Hroot'
    isplitl
    · iintro !> %D0 %he
      cases he
      iexact Hlb
    · iintro !> %h3 %D0 %he
      cases he
      ihave H := Hlf $$ %h3
      iexact H

/-- Keep the old floor until the file open commits. A missing file starts
at floor zero, and the new empty image comes from the caller. -/
theorem bornOpen_restFloor (c : DataNU) (L : GooseLocalGS GF) (γf γc : GName)
    (d : DA) (D : backend.Data) (n : Nat)
    (hD : d.db = some D ∨ (d.db = none ∧ D = ∅)) (hz : d.db = none → n = 0) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let old := orow d.db (fun A => dsKBFZ c γf (n = 0) d.prov A A)
        iprop(∃ f : Nat, floorAuth γf f ∗ ⌜n = 0 → f = 0⌝);
    ⊢ old -∗ □ (⌜d.db = none⌝ → dsKB c.γ d.prov D D) -∗ □ (⌜3 ≤ n⌝ → floorNz γf) -∗
      dsKB c.γ d.prov D D ∗
        ((dsKB c.γ d.prov D D -∗ old) ∧
         -- (I-S; codex-1 #92 7681996502, WAL lead 82) the floor unchanged, the opening receipt on the cap; past the
         -- boot the floor raised, its receipt on `γf` (codex-1 #92 7682113143, WAL lead 88)
         (monoNatLbOwn γc (uint.nat (metaIdx D)) ==∗
           floorCeilB γf γc (uint.nat (metaIdx D)) ∗ monoNatLbOwn γc (uint.nat (metaIdx D)) ∗
           □ (⌜3 ≤ n⌝ → monoNatLbOwn γf (uint.nat (metaIdx D))))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  dsimp only
  rcases hD with h | ⟨h, rfl⟩
  · simp only [h, orow_some]
    iintro H - #Hnz3
    iunfold dsKBFZ at H
    icases H with ⟨Hds, Hf⟩
    iframe Hds
    iunfold bornFloorZ at Hf
    icases Hf with ⟨%f, Hf, %hb⟩
    isplit
    · iintro Hds
      iunfold dsKBFZ; iframe Hds
      iunfold bornFloorZ; iexists f; iframe Hf; ipureintro; exact hb
    · iintro #Hlb
      iapply bornOpen_floor γf γc f _ n hb.1 $$ Hf Hlb Hnz3
  · simp only [h, orow_none]
    iintro ⟨%f, Hf, %hzero⟩ #Htie #Hnz3
    have hf := hzero (hz h)
    subst f
    isplitr
    · iapply Htie; ipureintro; trivial
    isplit
    · iintro -; iexists 0; iframe Hf; ipureintro; exact fun _ => rfl
    · iintro #Hlb
      iapply bornOpen_floor γf γc 0 _ n (Nat.zero_le _) $$ Hf Hlb Hnz3

/-- I-B, I-F. The open either commits the first-start client update or
uses the existing backend in a restart after the boot stage is closed. -/
def bornClient (L : GooseLocalGS GF) (γd γb : GName) (D : backend.Data)
    (odb : Option backend.Data) (b : Bool) (Q : DA → Unit → IProp GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop((⌜preCreateB D⌝ ∗ osAUncX (L := atCtxD L) (fun d => iprop(dataAbsU γd (1 : Qp).half d ∗
      ⌜∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkPreImageU D0⌝))
    (fun d _ => dataAbsU γd (1 : Qp).half (openStep d)) Q dataMB) ∨
    (⌜b = true ∧ odb ≠ none⌝ ∗ □ bootClosed γb))

theorem bornClient_open (L : GooseLocalGS GF) (γd γb : GName) (D : backend.Data)
    (d : DA) (b : Bool) (Q : DA → Unit → IProp GF) (E : CoPset)
    (hE : dataMB ⊆ E) (hD : d.db = some D ∨ (d.db = none ∧ D = ∅)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ bornClient L γd γb D d.db b Q -∗ dataAbsU γd (1 : Qp).half d -∗ notCrashed ={E, ∅}=∗
      notCrashed ∗ (⌜preCreateB D⌝ ∨ bootClosed γb) ∗
      ((|={∅, E}=> bornClient L γd γb D d.db b Q ∗ dataAbsU γd (1 : Qp).half d) ∧
       (|={∅, E}=> dataAbsU γd (1 : Qp).half {d with db := some D} ∗
        ((∃ x, Q x ()) ∨ ⌜b = true ∧ d.db ≠ none⌝))) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hau Hd Hnc
  iunfold bornClient at Hau
  icases Hau with (⟨%hp, Hau⟩ | ⟨%hr, #Hb⟩)
  · imod (fupd_mask_subseteq hE) with Hmc
    ihave Hacc := osAUncX_unfold _ _ _ dataMB $$ Hau
    unfold osAUncXPre
    imod Hacc $$ Hnc with ⟨%x, ⟨Hα, %hx⟩, Hnc, Hcl⟩
    icases dataAbsU_agree γd _ _ _ _ $$ Hα Hd with %he
    subst x
    imodintro
    iframe Hnc
    isplitr
    · ileft; ipureintro; exact hp
    isplit
    · icases Hcl with ⟨Hab, -⟩
      imod Hab $$ [Hα] with Hau
      · isplitl [Hα]; · iexact Hα
        ipureintro; exact hx
      imod Hmc with -
      imodintro
      iframe Hd
      iunfold bornClient
      ileft; iframe Hau; ipureintro; exact hp
    · have e : openStep d = {d with db := some D} := by
        rcases hD with h | ⟨h, rfl⟩
        · rw [openStep, h]; simp only [← h]
        · simp only [openStep, h]
      iunfold dataAbsU at Hα Hd
      imod ghostVar_update_halves (openStep d) γd _ _ $$ Hα Hd with ⟨Hα, Hd⟩
      icases Hcl with ⟨-, Hco⟩
      imod Hco $$ %() [Hα] with HQ
      · iunfold dataAbsU; iexact Hα
      imod Hmc with -
      imodintro
      isplitl [Hd]
      · isimp only [e] at Hd
        iunfold dataAbsU; iexact Hd
      ileft; iexists d; iexact HQ
  · have hd : d.db = some D := hD.resolve_right (fun h => hr.2 h.1)
    have e : {d with db := some D} = d := by rw [← hd]
    imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ E from Iris.Std.LawfulSet.empty_subset)) with Hmc
    imodintro
    iframe Hnc
    isplitr
    · iright; iexact Hb
    isplit
    · imod Hmc with -
      imodintro; iframe Hd
      iunfold bornClient; iright; iframe Hb; ipureintro; exact hr
    · imod Hmc with -
      imodintro
      rw [e]
      iframe Hd; iright; ipureintro; exact hr

/-- I-B, I-F, I-S. The born store's complete atomic open. An abort restores the
transaction and its cap. A commit registers the live recovery record, advances
the removal floor to the opened image, and publishes the new run precursor. -/
theorem bornOpenGlue_holds : bornOpenGlue.law (G := G) := by
  unfold bornOpenGlue.law
  intro cfg c img eqD L g γd γf WLb ht js hs p odb D γo γc Out gic gout isRestart Q hD Qu
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro hQu
  let path := dataBkPath cfg
  let pre := iprop(dataStoreB c img eqD L g γd γf WLb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs, hs)) none) ∗ ghostVar g.γpv (1 : Qp).half (p, odb) ∗
      tokQ γo ∗ £ 4 ∗ monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) ∗ □ (⌜odb = none⌝ → dsKB c.γ p D D) ∗
      bornClient L γd g.γb D odb isRestart Q)
  change pre ⊢ _
  iintro Hin
  ihave %hfs : ⌜∃ cx, theFs GF = some cx⌝ $$ [Hin]
  · iunfold pre at Hin
    icases Hin with ⟨#Hs, -⟩
    iunfold dataStoreB at Hs
    icases Hs with ⟨-, %hp, -⟩
    ipureintro; exact hp.2.1
  obtain ⟨cf, hfs⟩ := hfs
  haveI hne : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h := cf.ne
    rw [hS] at h
    exact h
  simp only [dataOpenUpdC, onFs_eq]
  iintro %P %W %Pk -
  iapply Fs.osAUnc_coiter _ _ _ pre _ $$ [] Hin
  iintro !> Hin
  unfold Fs.osAUncPre
  iintro Hnc
  iunfold pre at Hin
  icases Hin with ⟨#Hs, Hv, Hpc, Htok, Hlc, Hcap, #Htie, Hau⟩
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨#Hinv, -, #Hhand, -⟩
  imod inv_acc (dataBN_sub_openMaskB path) $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  icases ghostVar_agree g.γpv _ _ _ _ $$ Hpc Hpv with %hpv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpv
  isimp only [bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, HK, Hst, %w0, #HB0, %hn⟩
  have hz : d.db = none → n = 0 := fun h => (hn.2.1 h).1
  have hn1 : n = 1 → ¬ bkPreImageU D := by
    intro h1
    obtain ⟨D', hdb', hnb'⟩ := hn.2.2.1 h1
    rcases hD with h | ⟨h, -⟩
    · rw [h] at hdb'; cases hdb'; exact hnb'
    · rw [h] at hdb'; cases hdb'
  -- (I-S; codex-1 #92 7682113143, WAL lead 88) past the boot the rest's boot WAL has a synced record: the floor's witness
  ihave #Hnz3 : □ (⌜3 ≤ n⌝ → floorNz γf) $$ []
  · iintro !> %h3
    iapply floorNz_boot γf w0 (hn.2.2.2 (fun hnr => by rcases hn.1 hnr with h | ⟨h, -⟩ <;> omega)) $$ HB0
  icases bornOpen_restFloor c L γf γc d D n hD hz $$ HK Htie Hnz3 with ⟨Hds, Hfl⟩
  imod bornClient_open L γd g.γb D d isRestart Q _ (dataMB_sub_openB path) hD
      $$ Hau Hd Hnc with ⟨Hnc, Hstage, Hclient⟩
  ihave %hn0 : ⌜n = 0 → metaIdx D = W64 0⌝ $$ [Hn Hstage]
  · icases Hstage with (%hpre | #Hcl)
    · ipureintro; intro _; exact bkPreImageU_metaIdx hpre.2
    · iunfold bootClosed at Hcl
      ihave %hv := monoNatLbOwn_valid g.γb (1 : Qp).half n 3 $$ Hn Hcl
      ipureintro; intro h0; omega
  icases bornOpen_spine c eqD L g γf WLb d n js hs D γo γc hD hz hn0 hn1 $$ Hc Hds with
    ⟨Hdbn, Hfile, #Hcert, Hds, Hsp⟩
  icases bornOpen_payload c g.γb γc d.prov D n $$ Hds Hcert Hstage Hst Hcap with ⟨Hds, HK, #Hlb⟩
  imodintro
  isplitl [Hdbn Hfile HK]
  · isplitl [Hdbn]; · iExactEq Hdbn; rfl
    isplitl [Hfile]; · iExactEq Hfile; rfl
    iExactEq HK; rfl
  iframe Hnc
  isplit
  · iintro ⟨Hdbn, Hfile, HK⟩
    icases Hclient with ⟨Hab, -⟩
    imod Hab with ⟨Hau, Hd⟩
    icases Hsp with ⟨Hback, -⟩
    ihave Hc := Hback $$ [Hdbn] [Hfile]
    · iExactEq Hdbn; rfl
    · iExactEq Hfile; rfl
    icases Hfl with ⟨Hback, -⟩
    ihave Hf := Hback $$ Hds
    icases bornOpen_abort c g.γb γc d.prov D n $$ Hn HK with ⟨Hn, Hst, Hcap⟩
    imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrow Hn Hpf Hv' Htr Hc Hf Hst] with -
    · inext; ileft
      iunfold dataRepB
      iexists d
      iframe Hd Hl1 Hl2 Hpv Hrow
      iexists n
      iframe Hn Hpf
      iexists (BornPh.rest (some (js, hs, hs)) none)
      iframe Hv' Htr
      isimp only [bornModeB, BornPh.mode, dataBodyB]
      iframe Hc Hf Hst
      iexists w0; iframe HB0; ipureintro; exact hn
    imodintro
    try simp only
    iunfold pre
    iframe Hs Hv Hpc Htok Hlc Hcap Htie Hau
  iintro %y ⟨%hcr, #Hrec, Hout⟩
  icases Hclient with ⟨-, Hcommit⟩
  imod Hcommit with ⟨Hd, HQ⟩
  icases Hfl with ⟨-, Hcommit⟩
  imod Hcommit $$ Hlb with ⟨Hfr, #Hfl, #Hfz⟩
  icases (lc_split (n := 1) (m := 3)).1 $$ Hlc with ⟨Hlc, Hrest⟩
  icases (lc_split (n := 1) (m := 2)).1 $$ Hrest with ⟨H1, Hrest⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ Hrest with ⟨H2, H3⟩
  imod bornOpen_record c img L g γf WLb y.2 d.prov D γo γc Out gic gout path P W Pk
    $$ Hhand Hlc Hrec with #Hpo
  icases Hsp with ⟨-, Hcommit⟩
  ihave Hb := Hcommit $$ %y.1 %y.2 %hcr Hout Hpo Htok H1 H2 H3 Hfl Hfz Hfr
  imod ghostVar_update_halves (BornPh.ropen js γo γc d.db) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod ghostVar_update_halves (d.prov, some D) g.γpv _ _ $$ Hpc Hpv with ⟨Hpc, Hpv⟩
  imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrow Hn Hpf Hv' Htr Hb] with -
  · inext; ileft
    iunfold dataRepB
    iexists {d with db := some D}
    iframe Hd
    isplitl [Hl1]; · iexact Hl1
    isplitl [Hl2]; · iexact Hl2
    isplitl [Hpv]; · iexact Hpv
    isplitl [Hrow]; · iExactEq Hrow; rfl
    iexists n
    iframe Hn Hpf
    iexists (BornPh.ropen js γo γc d.db)
    isimp only [bornModeB, BornPh.mode]
    iframe Hv' Hb
    iExactEq Htr; rfl
  imodintro
  iapply hQu y
  iframe Hv Hpc HQ

end glue
end Perennial.EtcdGrove.etcd_dist.Skel

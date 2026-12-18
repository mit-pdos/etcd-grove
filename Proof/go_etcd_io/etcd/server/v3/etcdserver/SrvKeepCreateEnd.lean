/- Lean-first (no Rocq counterpart).

# A first start's keep slot at `wal.Create`'s end (hNS H7, plan §3 item 8; 2026-12-09)

`wal.Create.specSrv`'s end update, crash-aware, served from the keep slot at `.first false false true` and the WAL
row's lend (`notes/n3/h7-composition-plan.md` §2.2, §2.3; ledger "hNS H7 (d) + F1", amendments (t), (u), (x1),
(x3r), (x4)). The update reads the created WAL's fresh disk off the lend; its commit:
* cancels the lend (both halves of its token in the invariant);
* moves the slot's row to the opened WAL `h'` at `blank = true` (`walNoSaveF1`), the row's witness rehandled
  (`{k0 with h := h', cid}`: the key by (x4), the backend keep by `srvRehandleKbLaw`), `γc` shot at its open key;
* gives code a witness for `bootstrapContractK`'s success post (`srvCreateEndQ`): `kp`'s payload with the row
  witness's open key, its `i0` code's by the γk one-shot ((u), (x1)), its `srvKNOk` by the row's (x3r) tie.

Defs tier: lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FirstContractK
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalLentDiscard

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

theorem srvKeepN_sub_walAuMask : (↑srvKeepN : CoPset) ⊆ WalFs.walAuMask := by
  have h1 : (↑srvKeepN : CoPset) ## ↑Fs.osN := ndot_ne_disjoint nroot (by decide)
  have h2 : (↑srvKeepN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
  have h3 : (↑srvKeepN : CoPset) ## ↑WalFs.walN := ndot_ne_disjoint nroot (by decide)
  intro p hp
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 p ⟨hp, hn⟩⟩, fun hn => h2 p ⟨hp, hn⟩⟩,
    fun hn => h3 p ⟨hp, hn⟩⟩

theorem walLentN_sub_walAuMask_keep : (↑walLentN : CoPset) ⊆ WalFs.walAuMask \ ↑srvKeepN := by
  have h : (↑walLentN : CoPset) ## ↑srvKeepN := ndot_ne_disjoint nroot (by decide)
  intro p hp
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨walLentN_sub_walAuMask p hp, fun hn => h p ⟨hp, hn⟩⟩

section createEnd
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem srvKPayEq_refl (k : SrvKN GF) : srvKPayEq k k := by
  unfold srvKPayEq; simp

/-- `srvKNOk` survives a rehandle at the same WAL area whose metadata is the server's at the new cluster id. -/
theorem srvKNOk_rehandle {γ : SrvRaft} {id : w64} {dd : GoString} {k : SrvKN GF} (hk : srvKNOk γ id dd k)
    (h' : WalH GF) (c : w64) (ha : h'.toWalA = k.h.toWalA) (hmd : h'.md = walMetaEnc id c) :
    srvKNOk γ id dd { k with h := h', cid := c } := by
  obtain ⟨o1, o2, -, o4, o5, o6, o7, o8, o9, o10, o11⟩ := hk
  have hdir : h'.dir = k.h.dir := congrArg WalA.dir ha
  have hR : h'.R = k.h.R := congrArg WalA.R ha
  have hr : h'.r = k.h.r := congrArg WalA.r ha
  have hjr : h'.jr = k.h.jr := congrArg WalA.jr ha
  refine ⟨o1, ?_, hmd, o4, o5, ?_, ?_, ?_, ?_, o10, o11⟩ <;> dsimp only
  · rw [hdir]; exact o2
  · rw [hR]; exact o6
  · rw [hR, hr, hjr]; exact o7
  · rw [hr]; exact o8
  · rw [hr, hdir]; exact o9

instance srvRehandleKbLaw_persistent (Kb : SrvKN GF → IProp GF) : Persistent (srvRehandleKbLaw Kb) := by
  unfold srvRehandleKbLaw; infer_instance

/-- The witness `Create`'s end gives code: `kp`'s payload, the opened WAL `h'` at the cluster id `cid`, the row
witness `k0`'s open key (`i0`, `J`, `jd`), code's backend names `γb`. -/
def srvKCreated (kp k0 : SrvKN GF) (h' : WalH GF) (cid : w64) (γb : backend.VDB) : SrvKN GF :=
  { kp with h := h', cid := cid, i0 := k0.i0, J := k0.J, jd := k0.jd, γb := γb }

/-- What `Create`'s end update gives code: a witness for `bootstrapContractK`'s success post at the opened WAL `h'`,
its backend file `i0` and backend names `γb` code's, `γc` shot at its open key, and code's phase half back. -/
def srvCreateEndQ (γ : SrvRaft) (id : w64) (dd : GoString) (γph : GName) (kr : SrvKeepKey GF) (kp : SrvKN GF)
    (i0 : Ino) (γb : backend.VDB) (h' : WalH GF) : IProp GF :=
  iprop(∃ k : SrvKN GF, ⌜srvKPayEq k kp ∧ k.h = h' ∧ srvKNOk γ id dd k ∧ kr (.first false false true) k ∧
      k.i0 = i0 ∧ k.γb = γb⌝ ∗
    dghostVar kp.γc DFrac.discard (some (srvOpenKey k)) ∗ srvKeepPh γph (1 : Qp).half (.first false false true))

/-- (hNS H7, plan §3 item 8) **`wal.Create.specSrv`'s end update from the slot and the lend**: given the slot at
`.first false false true` (code's phase half), code's halves of the WAL row's state ghost at the lend `γl`, of the
lend's token and of its state ghost at the created WAL `(i, fresh)`, code's copy of the lend's invariant (over the area
`a`, code's witness `kp`'s), code's copy of the backend file's one-shot `γk` at `i0`, and the opened WAL `h'` (area
`a`, incarnation `i`, the server's metadata `walMetaEnc id cid`): the end update, whose commit moves the row to `h'`
and gives code `srvCreateEndQ`. -/
theorem srvKeepFirst_createEnd (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF) (a : WalA GF) (hka : kp.h.toWalA = a)
    (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k)
    (hL h' : WalH GF) (hLa : hL.toWalA = a) (ha' : h'.toWalA = a) (cid : w64) (i : Nat) (hinc : h'.γ.inc = i)
    (hmd : h'.md = walMetaEnc id cid) (i0 : Ino) (γb : backend.VDB) (γl γs : GName) :
    ⊢ srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
        hG.goose_localGS -∗
      srvRehandleKbLaw Kb -∗
      srvKeepPh γph (1 : Qp).half (.first false false true) -∗
      ghostVar kp.γw (1 : Qp).half (WalRowSt.lent γl) -∗ dghostVar γl (DFrac.own (1 : Qp).half) () -∗
      ghostVar γs (1 : Qp).half (i, some (walDurFresh (walMetaEnc id cid))) -∗
      inv walLentN (walLentI hL γl γs) -∗ dghostVar kp.γk DFrac.discard (some i0) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(AU <{ WalFs.walDiskAtI a.dir i (walDurFresh (walMetaEnc id cid)) }> @ WalFs.walAuMask, ∅
         <{ walHistH h' [] true,
           COMM (notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ srvCreateEndQ γ id dd γph kr kp i0 γb h') }>)) := by
  obtain ⟨aL, injL, wL, γL, mdL, γhL⟩ := hL
  obtain ⟨a', inj', w', γ', md', γh'⟩ := h'
  simp only at hLa ha' hinc hmd
  subst hLa ha' hinc
  iintro #Hinv #HO2 Hph Hw Ht Hs #Hlinv #Hkc Hnc
  iauintro
  unfold atomic_acc
  -- the slot opened
  imod srvKeepInv_acc γ id dd γd RaftState.init Kb Kbc kr γph γt hG.goose_localGS WalFs.walAuMask
    srvKeepN_sub_walAuMask $$ Hinv Hnc with ⟨Hnc, Hb, Hcl⟩
  iunfold srvKeepBody at Hb
  icases Hb with ⟨Hlc, Hb⟩
  unfold srvKeepPh
  imod later_exists_except0 $$ Hb with ⟨%ph, >Hph', Hat⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hph Hph' with %Heq
  subst Heq
  simp only [srvKeepAt, Bool.false_eq_true, ↓reduceIte, Bool.or_true]
  icases Hat with ⟨-, Hat⟩
  imod later_exists_except0 $$ Hat with ⟨%h, Hat⟩
  imod later_exists_except0 $$ Hat with ⟨%blank, >%Hp, Hwk, Hrow, >%Hties, Hdk, Hrs, Hrest⟩
  have hkp : ∀ ph, kr ph kp := hkr kp (srvKPayEq_refl kp)
  have hha : kp.h.toWalA = h.toWalA := Hp.2.2.2.2.2 kp _ (hkp (.first false false true))
  have hha' : h.toWalA = a' := hha.symm.trans hka
  obtain ⟨ah, injh, wh, γhh, mdh, γhhh⟩ := h
  simp only at hha'
  subst hha'
  obtain ⟨⟨γk1, hγkt⟩, hγt⟩ := Hties
  -- the row's witness
  icases Hrest with ⟨Htok, Hγd, Hk0⟩
  imod later_exists_except0 $$ Hk0 with ⟨%k0, >%Hk0, Hsp, HKb, >#Hγk0, Htie⟩
  obtain ⟨hok0, hkey0, hk0h, hreh0⟩ := Hk0
  -- (x1) the witness's backend file is code's
  have e1 : k0.γk = kp.γk := (hγkt k0 _ hkey0).trans (hγkt kp _ (hkp (.first false false true))).symm
  ihave %hi0 := dghostVar_agree k0.γk (some k0.i0) DFrac.discard (some i0) DFrac.discard $$ Hγk0 [Hkc]
  · rw [e1]; iexact Hkc
  have hi0' : k0.i0 = i0 := Option.some.inj hi0
  -- the γc tie: the witness's `γc` is `kp`'s
  imod later_exists_except0 $$ Hdk with ⟨%γc1, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%γo1, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%γoq1, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%γk2, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%γdr2, Hdk⟩
  icases Hdk with ⟨>%Hγc1, Hdk⟩
  have e2 : k0.γc = kp.γc := (Hγc1 k0 _ hkey0).1.trans (Hγc1 kp _ (hkp (.first false false true))).1.symm
  -- the WAL row's state ghost is `kp`'s
  imod later_exists_except0 $$ Hrow with ⟨%γw', Hrow⟩
  icases Hrow with ⟨>%Hγw', Hrow⟩
  have hw' : kp.γw = γw' := Hγw' kp _ (hkp (.first false false true))
  rw [hw']
  -- the lend opened: the created WAL's fresh disk
  imod inv_acc walLentN_sub_walAuMask_keep $$ Hlinv with ⟨Hi, Hlclose⟩
  rw [walLentI_eq]
  icases Hi with (>Hc | >Hf)
  rotate_left
  · iexfalso; iapply walLent_tok_excl γl $$ Hf Ht
  ihave ⟨Hc, Hs1, Hs2⟩ := walLentC_agree _ γs _ (some (walDurFresh (walMetaEnc id cid))) $$ Hc Hs
  iunfold walLentCI at Hc
  icases Hc with ⟨Hd, %hd, Hcln⟩
  icases Hcln with (%hn | #Hcln)
  · cases hn
  cases blank
  rotate_left
  · -- `blank = true`: the row's opened WAL excludes the fresh disk
    iunfold walNoSaveR at Hrow
    simp only [Bool.and_self, ↓reduceIte]
    icases Hrow with ⟨-, Hf1⟩
    iunfold walNoSaveF1 at Hf1
    icases Hf1 with ⟨>Hwh0, -, -⟩
    iexfalso
    iapply walHistH_dirIsI_excl _ [] true _ _ _ $$ Hwh0 Hd
  -- `blank = false`: the row is lent, at `γl`
  iunfold walNoSaveR at Hrow
  simp only [Bool.and_false, Bool.false_eq_true, ite_false]
  icases Hrow with ⟨Hdd, Hrow⟩
  icases Hrow with (Hown | Hlent)
  · imod later_exists_except0 $$ Hown with ⟨%i1, Hown⟩
    imod later_exists_except0 $$ Hown with ⟨%o1, Hown⟩
    icases Hown with ⟨-, >Hw1⟩
    iexfalso
    icases ghostVar_agree _ _ _ _ _ $$ Hw1 Hw with %Heq
    cases Heq
  icases Hlent with ⟨-, Hlent⟩
  imod later_exists_except0 $$ Hlent with ⟨%γl', Hlent⟩
  imod later_exists_except0 $$ Hlent with ⟨%γs', Hlent⟩
  icases Hlent with ⟨HF, >Hw1⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hw1 Hw with %Heq
  cases Heq
  iunfold walLentF at HF
  icases HF with ⟨>Ht1, Hrinv⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_nil, tforall_nil, Std.Tele.app, ULift.down]
  isplitl [Hd]
  · iunfold WalFs.walDiskAtI; iexact Hd
  isplit
  · -- abort: the lend and the slot closed unchanged
    iintro Hd
    imod Hclose with -
    imod Hlclose $$ [Hd Hs1] with -
    · inext
      ileft
      iapply (walLentC_iff _ γs).2
      iexists γ'.inc, some (walDurFresh (walMetaEnc id cid))
      iframe Hs1
      iunfold walLentCI
      iunfold WalFs.walDiskAtI at Hd
      iframe Hd Hcln
      ipureintro; exact hd
    imod Hcl $$ [Hlc Hph' Hwk Hrs Htok Hγd Hsp HKb Htie Hdk Hdd Hw1 Ht1 Hrinv] with -
    · inext
      iunfold srvKeepBody
      unfold srvKeepPh
      iframe Hlc
      iexists SrvKeepPh.first false false true
      iframe Hph'
      simp only [srvKeepAt, Bool.false_eq_true, ↓reduceIte, Bool.or_true]
      isplitr
      · ipureintro; simp
      iexists ⟨ah, injh, wh, γhh, mdh, γhhh⟩, false
      simp only [Bool.false_eq_true]
      isplitr
      · ipureintro; exact Hp
      iframe Hwk
      isplitl [Hdd Hw1 Ht1 Hrinv]
      · iexists γw'
        isplitr
        · ipureintro; exact Hγw'
        iunfold walNoSaveR
        simp only [Bool.and_false, Bool.false_eq_true, ite_false]
        iframe Hdd
        iright
        isplitr
        · ipureintro; trivial
        iexists γl, γs'
        iframe Hw1
        iunfold walLentF
        iframe Ht1 Hrinv
      isplitr
      · ipureintro; exact ⟨⟨γk1, hγkt⟩, hγt⟩
      isplitl [Hdk]
      · iexists γc1, γo1, γoq1, γk2, γdr2
        iframe Hdk
        ipureintro; exact Hγc1
      iframe Hrs Htok Hγd
      iexists k0
      iframe Hsp HKb Hγk0 Htie
      ipureintro; exact ⟨hok0, hkey0, hk0h, hreh0⟩
    imodintro
    iframe Hph Hw Ht Hs2 Hnc
  · -- commit: the lend cancelled, the row at the opened WAL `h'`, `γc` shot
    iintro Hwh
    imod Hclose with -
    icombine Ht1 Ht as Htt
    imod Hlclose $$ [Htt] with -
    · inext; iright; iexact Htt
    icases Htie with (⟨-, >Hpend⟩ | ⟨>%hbad, -⟩)
    rotate_left
    · exact hbad.elim
    imod dghostVar_update (some (srvOpenKey { k0 with h := (⟨ah, inj', w', γ', md', γh'⟩ : WalH GF), cid := cid }))
      k0.γc (none : Option SrvOpenKeyT) $$ Hpend with Hpend
    imod dghostVar_persist k0.γc 1 _ $$ Hpend with #Hshot
    have hk0a : (⟨ah, inj', w', γ', md', γh'⟩ : WalH GF).toWalA = k0.h.toWalA := by rw [hk0h]
    imod Hcl $$ [Hlc Hph' Hwk Hrs Htok Hγd Hsp HKb Hdk Hdd Hwh] with -
    · inext
      iunfold srvKeepBody
      unfold srvKeepPh
      iframe Hlc
      iexists SrvKeepPh.first false false true
      iframe Hph'
      simp only [srvKeepAt, Bool.false_eq_true, ↓reduceIte, Bool.or_true]
      isplitr
      · ipureintro; simp
      iexists ⟨ah, inj', w', γ', md', γh'⟩, true
      isplitr
      · ipureintro; exact Hp
      isplitl [Hwk]
      · rw [show srvWalKeep (⟨ah, inj', w', γ', md', γh'⟩ : WalH GF) = srvWalKeep ⟨ah, injh, wh, γhh, mdh, γhhh⟩ from rfl]
        iexact Hwk
      isplitl [Hdd Hwh]
      · iexists γw'
        isplitr
        · ipureintro; exact Hγw'
        iunfold walNoSaveR
        simp only [Bool.and_self, ↓reduceIte]
        iframe Hdd
        iunfold walNoSaveF1
        iframe Hwh Hcln
        ipureintro; exact ⟨rfl, id, cid, hmd⟩
      isplitr
      · ipureintro; exact ⟨⟨γk1, hγkt⟩, hγt⟩
      isplitl [Hdk]
      · iexists γc1, γo1, γoq1, γk2, γdr2
        isplitr
        · ipureintro; exact Hγc1
        rw [show dataKeepF (⟨ah, inj', w', γ', md', γh'⟩ : WalH GF) dd true true γc1 γo1 γoq1 γk2 γdr2 =
          dataKeepF ⟨ah, injh, wh, γhh, mdh, γhhh⟩ dd true true γc1 γo1 γoq1 γk2 γdr2 from rfl]
        iexact Hdk
      iframe Hrs Htok Hγd
      iexists { k0 with h := (⟨ah, inj', w', γ', md', γh'⟩ : WalH GF), cid := cid }
      isplitr
      · ipureintro
        exact ⟨srvKNOk_rehandle hok0 _ cid hk0a hmd, hreh0 _ cid _ hk0a, rfl,
          fun h'' c ph e => hreh0 h'' c ph (e.trans hk0a)⟩
      iframe Hsp Hγk0
      isplitl [HKb]
      · iunfold srvRehandleKbLaw at HO2
        iapply HO2 $$ %k0 %_ %cid %hk0a HKb
      iright
      isplitr
      · ipureintro; trivial
      iexact Hshot
    imodintro
    iframe Hnc
    iunfold srvCreateEndQ
    have hγk := hγt kp _ (hkp (.first false false true))
    obtain ⟨o1, o2, -, o4, o5, o6, o7, o8, o9, o10, o11⟩ := hok0
    rw [hk0h] at o2 o6 o7 o8 o9
    have hpay : srvKPayEq (srvKCreated kp k0 ⟨ah, inj', w', γ', md', γh'⟩ cid γb) kp := by
      unfold srvKPayEq srvKCreated
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hka.symm, rfl, rfl, rfl, rfl, rfl⟩
    iexists srvKCreated kp k0 ⟨ah, inj', w', γ', md', γh'⟩ cid γb
    unfold srvKeepPh
    iframe Hph
    isplitr
    · ipureintro
      refine ⟨hpay, rfl, ⟨hγk.1, o2, hmd, ?_, o5, o6, o7, o8, o9, o10, o11⟩, hkr _ hpay _, hi0', rfl⟩
      obtain ⟨r, hr⟩ := hγk.1
      show kp.γ.snapLoc id = some kp.γd
      rw [hr]; exact hγk.2
    rw [← e2, show srvOpenKey (srvKCreated kp k0 ⟨ah, inj', w', γ', md', γh'⟩ cid γb) =
      srvOpenKey { k0 with h := (⟨ah, inj', w', γ', md', γh'⟩ : WalH GF), cid := cid } from rfl]
    iexact Hshot


/-- (hNS H7, (d)+F1 amendment (x4)) **A witness of the caller's payload stays one when rehandled** at the same WAL
area: the key `kr`, which holds of every witness of `kp`'s payload, holds of the rehandled witness. -/
theorem srvKPayEq_rehandle {k kp : SrvKN GF} (hk : srvKPayEq k kp) (h' : WalH GF) (c : w64)
    (ha : h'.toWalA = k.h.toWalA) : srvKPayEq { k with h := h', cid := c } kp := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hk
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, ha.trans e10, e11, e12, e13, e14, e15⟩

/-- (hNS H7, (d)+F1 amendments (u), (x4), the `e` flip's part on the amended row) **The slot's `e` arm at the flip**,
for a witness `k` of the caller's payload `kp` over the row's WAL `h`, at `blank = false`: the backend file's one-shot
`γk` shot at the witness's `i0` (T4 rev. 3, G-F2, #84 7547214090: shot by the open's commit, which joins code's half
with the row's; read here), `γc`'s pending token into the tie, and (x4) from the key's hypothesis `hkr`. The rest of the flip (the `db` row's move, the data row raised by `dataKeepF_raiseE`, `Kb k` by (O1)) is
`srvKeepFirst_flipE`'s (h7-n4-specs §4.2). -/
theorem srvKeepFirst_eArm (γ : SrvRaft) (id : w64) (dd : GoString) (Kb : SrvKN GF → IProp GF) (kr : SrvKeepKey GF)
    (kp : SrvKN GF) (hkr : ∀ k : SrvKN GF, srvKPayEq k kp → ∀ ph, kr ph k) (k : SrvKN GF) (hk : srvKPayEq k kp)
    (hok : srvKNOk γ id dd k) (h : WalH GF) (hkh : k.h = h) :
    ⊢ osSpineDur k.jd [go!"member", go!"snap"] k.J -∗ Kb k -∗ dghostVar kp.γk DFrac.discard (some k.i0) -∗
      dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT) ==∗
      dghostVar kp.γk DFrac.discard (some k.i0) ∗
      ∃ k : SrvKN GF, ⌜srvKNOk γ id dd k ∧ kr (.first false false true) k ∧ k.h = h ∧
          ∀ (h' : WalH GF) (c : w64) (ph : SrvKeepPh), h'.toWalA = k.h.toWalA → kr ph { k with h := h', cid := c }⌝ ∗
        osSpineDur k.jd [go!"member", go!"snap"] k.J ∗ Kb k ∗ dghostVar k.γk DFrac.discard (some k.i0) ∗
        ((⌜false = false⌝ ∗ dghostVar k.γc (DFrac.own 1) (none : Option SrvOpenKeyT)) ∨
         (⌜false = true⌝ ∗ dghostVar k.γc DFrac.discard (some (srvOpenKey k)))) := by
  iintro Hsp HKb #Hk Hc
  imodintro
  have ek : k.γk = kp.γk := hk.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ec : k.γc = kp.γc := hk.2.2.2.2.2.2.1
  iframe Hk
  iexists k
  iframe Hsp HKb
  isplitr
  · ipureintro
    exact ⟨hok, hkr k hk _, hkh, fun h' c ph ha => hkr _ (srvKPayEq_rehandle hk h' c ha) ph⟩
  rw [ek, ec]
  iframe Hk
  ileft
  iframe Hc
  ipureintro; rfl

end createEnd

end EtcdGrove
end Perennial

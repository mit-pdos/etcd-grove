/-
Lean-first (no Rocq counterpart).

The proof of `server.shared`: `s.db.Begin(false)` over the read LP (`srvRead.law`; on `Begin`'s error
arm the returned update is committed by the server itself, `readAUOf_self`), the raise at its return
(`srvRaise.law`) and `valsNE` of the data read (`srvVals.law`); then one goroutine per operation, each
running `runOp` on a share of the read-only transaction and of the operations' slice (half of what the
server still holds, `dhalf`) with the level-2 token of its own fresh thread token, and storing its
result into its element of `rs` (`ownSlice_replicate_acc`). The wait group is the leveled thread-token
join at pending level 2 (`sync.tokJoinL`): `Add` deposits the server's level-2 token, the `go`
statement gives it back. Each `Done` hands over the goroutine's element, result and share; the adder's
proposition accumulates them, with the wand rebuilding the whole transaction and slice from what the
server still holds. After `Wait`, `rollback` gives the reader's slot back. The data is unchanged by
read-only operations (`runOpsA_ro_fst`), so the goroutines' results, in any order, are the model's
(`ResRel`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__shared
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__runOp
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.rollback
public import Spec.go_etcd_io.bbolt.DB__Begin
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvShared
public import Perennial.Proof.sync.WaitGroupTokJoinL
public import Perennial.Proof.sync.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- The wait group's namespace. -/
def sharedN : Namespace := nroot.@"etcdapi_shared"

section shares
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- A share of the transaction, of the operations' slice, and of the server's key token `kn` (its reader
token, which `runOp` takes as `srvRd`). -/
def shX (tx : Loc) (γ : bbolt.BoltName) (D : Data) (opsl : GoSlice) (ops : List EOp) (kn : GName) (q : Qp)
    (d : DFrac) (kf : Qp) : IProp GF :=
  iprop(bbolt.boltTx tx γ q (bbolt.TxView.ro D) ∗ opsl ↦*{d} ops ∗ ghostVar kn kf false)

theorem shX_half tx γ D opsl ops kn q d kf :
    shX (GF := GF) tx γ D opsl ops kn q d kf ⊣⊢
      shX tx γ D opsl ops kn q.half (dhalf d) kf.half ∗ shX tx γ D opsl ops kn q.half (dhalf d) kf.half := by
  unfold shX
  have ht := (Fractional.fractional (Φ := fun q => bbolt.boltTx (GF := GF) tx γ q (bbolt.TxView.ro D))
    q.half q.half)
  have ho := (ownSlice_dfractional (GF := GF) opsl ops).dfractional (dhalf d) (dhalf d)
  have hk := ghostVar_split_half (GF := GF) kn kf false
  simp only [Qp.half_add_half, dhalf_op] at ht ho
  constructor
  · iintro ⟨Ht, Ho, Hk⟩
    icases ht.1 $$ Ht with ⟨Ht1, Ht2⟩
    icases ho.1 $$ Ho with ⟨Ho1, Ho2⟩
    icases hk.1 $$ Hk with ⟨Hk1, Hk2⟩
    iframe
  · iintro ⟨⟨Ht1, Ho1, Hk1⟩, ⟨Ht2, Ho2, Hk2⟩⟩
    isplitl [Ht1 Ht2]
    · iapply ht.2; iframe
    isplitl [Ho1 Ho2]
    · iapply ho.2; iframe
    · iapply hk.2; iframe

/-- Goroutine `k`'s `Done`: its element, its result, and its share back. -/
def shSlot (tx : Loc) (γ : bbolt.BoltName) (D : Data) (opsl rsl : GoSlice) (ops : List EOp) (kn : GName)
    (q : Qp) (d : DFrac) (kf : Qp) (k : Nat) : IProp GF :=
  iprop(∃ (r : EResult) (rA : ResA),
    typedPointsto (sliceIndexRef EResult ((k : Nat) : Int) rsl) r (DFrac.own 1) ∗
    resOwn (DFrac.own 1) r rA ∗ shX tx γ D opsl ops kn q d kf ∗
    ⌜∀ o, ops[k]? = some o → rA = (applyA D false o).2 ∨ (o.Kind' = kSnapshot ∧ rA.code = cErr)⌝)

/-- What the first `k` goroutines handed over, and the wand rebuilding the whole transaction and
slice from the server's share `(q, d)`. -/
def shAcc (tx : Loc) (γ : bbolt.BoltName) (D : Data) (opsl rsl : GoSlice) (ops : List EOp) (kn : GName)
    (dq : DFrac) (kf0 : Qp) (q : Qp) (d : DFrac) (kf : Qp) (k : Nat) : IProp GF :=
  iprop(∃ (xs : List EResult) (rsA : List ResA),
    ([∗list] c ↦ x ∈ xs, typedPointsto (sliceIndexRef EResult ((c : Nat) : Int) rsl) x (DFrac.own 1)) ∗
    ([∗list] r;ra ∈ xs;rsA, resOwn (DFrac.own 1) r ra) ∗
    ⌜xs.length = k ∧ ResRel false D (ops.take k) rsA⌝ ∗
    (shX tx γ D opsl ops kn q d kf -∗ shX tx γ D opsl ops kn 1 dq kf0))

theorem shAcc_snoc tx γ D opsl rsl ops kn dq kf0 q d kf (k : Nat) (hok : ∀ o ∈ ops, opOk false o)
    (hk : k < ops.length) :
    shAcc (GF := GF) tx γ D opsl rsl ops kn dq kf0 q d kf k ∗
        shSlot tx γ D opsl rsl ops kn q.half (dhalf d) kf.half k ⊢
      shAcc tx γ D opsl rsl ops kn dq kf0 q.half (dhalf d) kf.half (k + 1) := by
  unfold shAcc shSlot
  iintro ⟨⟨%xs, %rsA, Hel, Hres, %hacc, Hw⟩, ⟨%r, %rA, Hr, HrA, HX, %hrel⟩⟩
  iexists xs ++ [r], rsA ++ [rA]
  isplitl [Hel Hr]
  · iapply BigSepL.bigSepL_snoc.2
    rw [hacc.1]
    iframe
  isplitl [Hres HrA]
  · iapply BigSepL2.bigSepL2_snoc.2
    iframe
  isplitr
  · ipureintro
    refine ⟨by simp [hacc.1], ?_⟩
    obtain ⟨o, ho⟩ : ∃ o, ops[k]? = some o := ⟨_, List.getElem?_eq_getElem hk⟩
    rw [List.take_add_one, ho]
    simp only [Option.toList_some]
    refine ResRel_snoc false o rA D _ rsA hacc.2 ?_
    rw [runOpsA_ro_fst D _ (fun o ho => hok o (List.mem_of_mem_take ho))]
    exact hrel o ho
  · iintro Hm
    iapply Hw
    iapply (shX_half tx γ D opsl ops kn q d kf).2
    iframe

end shares

theorem server.shared.wp_proof
    (hBegin : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.DB.Begin.spec (GF := GF) (hG := hG))
    (wp_runOp : server.runOp.spec (GF := GF) (hG := hG))
    (wp_rollback : rollback.spec (GF := GF) (hG := hG))
    (hRead : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvRead.law (GF := GF) (hG := hG))
    (hRaise : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvRaise.law (GF := GF) (hG := hG))
    (hVals : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvVals.law (GF := GF) (hG := hG)) :
    server.shared.spec (GF := GF) (hG := hG) := by
  intro _ _ _ _ _ s g sn c q tok opsl ops dq h3 hok
  wp_start as ⟨Hs, #Hsnap, Hlp, Hcall, Hops, Htt⟩
  icases Hcall with ⟨%τc, #Hcall⟩
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  unfold srvShare
  icases Hs with ⟨%db, Hdb, #Hbolt, #Hgen, Hcell, Hkey, %Rk, %dirk, %jk, %γs, #Hsa⟩
  ihave #Hgen' := Hgen
  unfold srvGenCtx
  icases Hgen' with ⟨#Hsrv, #Hlog, #Hclk, %hγ, -, -⟩
  icases (threadTokFrom_lend12 h3).1 $$ Htt with ⟨H1, H2, H3⟩
  ihave H1 : levelTok c.γ.lvl $$ [H1]
  · rw [hγ.2]; iexact H1
  ihave Hau := hRead g sn c q.half tok τc hγ.1 $$ [$Hsrv $Hlog $Hclk $Hcell $Hlp $Hcall]
  try wp_auto
  wp_apply (hBegin true db c.γ false (readPost sn g c q.half tok) 1 false false false) $$ [Hbolt H1 Hau] as %tx %err Hpost
  · iframe Hbolt
    isimp only [Bool.false_eq_true, ↓reduceIte]
    iframe H1 Hau
  icases Hpost with (⟨%Herr, #Htxdb, %D, Htx⟩ | ⟨⟨%Herr, %Htx0⟩, -, Hback⟩)
  · -- `Begin` succeeded
    subst Herr
    try isimp only [Bool.false_eq_true, ↓reduceIte] at Htx
    icases Htx with ⟨Htx, %ν, HP, #Hsyn⟩
    iunfold readPost at HP
    icases HP with ⟨Hcell, %es0, %τ, #Hlb, #Hτ, %hD⟩
    try wp_auto
    iapply (wp_ncfupd _ _ (by rfl))
    unfold ncfupd
    iintro Hnc
    ihave Hraise := hRaise g sn c q.half (es0 ++ [Ev.read tok τ]) ν
      (by rw [nCommits_snoc_read]; exact hD.2) $$ [$Hsrv $Hlog $Hcell $Hlb $Hsyn]
    imod Hraise $$ Hnc with ⟨Hnc, Hcell, #Hdur⟩
    ihave Hv := hVals g sn c q.half (es0 ++ [Ev.read tok τ]) $$ [$Hsrv $Hlog $Hcell $Hlb]
    imod Hv $$ Hnc with ⟨Hnc, Hcell, %hv⟩
    rw [stEnd_snoc_read, ← hD.1] at hv
    imodintro
    iframe Hnc
    ihave %Hlo := ownSlice_len $$ Hops
    obtain ⟨n, hn⟩ : ∃ n, sint.nat opsl.len = n := ⟨_, rfl⟩
    have Hon : ops.length = n := Hlo.1.trans hn
    have hnZ : (n : Int) = sint.Z opsl.len := by rw [← hn]; have := Hlo.2; word
    try wp_auto
    wp_apply (wp_slice_make2 (V := EResult) opsl.len) as %rsl ⟨Hrs, -⟩
    · ipureintro; exact Hlo.2
    ihave %Hrl := ownSlice_len $$ Hrs
    simp only [List.length_replicate] at Hrl
    have hRl : sint.Z rsl.len = (n : Int) := by
      rw [hnZ]; have h1 := Hrl.1; have h2 := Hrl.2; have h3 := Hlo.2; word
    ihave Hrs : rsl ↦* List.replicate n (zero_val EResult) $$ [Hrs]
    · rw [← hn]; iexact Hrs
    icases ownSlice_replicate_acc rsl n (zero_val EResult) $$ Hrs with ⟨Hel, Hback⟩
    try wp_auto
    rename_i ui_ptr
    irename : (ui_ptr ↦ (_ : w64) : IProp GF) => Hui
    have hb : 2 * threadBound GF ≤ 2 ^ 31 := by
      have := ThreadBoundLe.threadBound_le (GF := GF) (k := 2 ^ 30 - 1); omega
    imod sync.init_WaitGroup (sharedN.@"wg") wg_ptr $$ wg with ⟨%γwg, Hwg⟩
    imod sync.tokJoinL.init sharedN 2 wg_ptr γwg ⊤ hb $$ Hwg with Hwg
    ihave Hwg := sync.tokJoinL.ownAdder_wand
      (shAcc tx c.γ D opsl rsl ops sn.key dq q.half 1 dq q.half (sint.nat (W64 0)))
      sharedN 2 wg_ptr 0 iprop(True) $$ [] Hwg
    · iintro _
      unfold shAcc
      iexists [], []
      isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
      isplitr; · iapply BigSepL2.bigSepL2_nil.2; iempintro
      isplitr; · ipureintro; exact ⟨rfl, ResRel_nil false D⟩
      iintro H; iexact H
    ipersist rs
    ipersist tx
    ipersist ops
    ipersist s
    have H00 : sint.nat (W64 0) = 0 := rfl
    ihave Hel : ([∗list] c ∈ List.range' (sint.nat (W64 0)) (n - sint.nat (W64 0)),
        typedPointsto (sliceIndexRef EResult ((c : Nat) : Int) rsl) (zero_val EResult)
          (DFrac.own 1) : IProp GF) $$ [Hel]
    · rw [H00, Nat.sub_zero, ← List.range_eq_range']; iexact Hel
    ihave HX : shX tx c.γ D opsl ops sn.key 1 dq q.half $$ [Htx Hops Hkey]
    · unfold shX; iframe
    ihave HI : (∃ (k : w64) (uk : w64) (qr : Qp) (dr : DFrac) (kr : Qp),
        "i" ∷ i_ptr ↦ k ∗ "Hui" ∷ ui_ptr ↦ uk ∗ "H2" ∷ levelTok 2 ∗
        "Hwg" ∷ sync.tokJoinL.ownAdder sharedN 2 wg_ptr (sint.nat k)
          (shAcc tx c.γ D opsl rsl ops sn.key dq q.half qr dr kr (sint.nat k)) ∗
        "Hel" ∷ ([∗list] c ∈ List.range' (sint.nat k) (n - sint.nat k),
          typedPointsto (sliceIndexRef EResult ((c : Nat) : Int) rsl) (zero_val EResult)
            (DFrac.own 1)) ∗
        "HX" ∷ shX tx c.γ D opsl ops sn.key qr dr kr ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z opsl.len⌝ : IProp GF)
      $$ [i Hui H2 Hwg Hel HX]
    · iexists W64 0, _, 1, dq, q.half
      iframe
      ipureintro
      exact ⟨by decide, Hlo.2⟩
    wp_for HI
    by_cases Hif : sint.Z k < sint.Z opsl.len
    · (try simp only [decide_eq_true Hif, ↓reduceIte]); wp_pures; cleanup_bool_decide
      (try wp_auto); cleanup_bool_decide
      have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z opsl.len := ⟨Hk.1, Hif⟩
      have hkn : sint.nat k < n := by rw [← hn]; word
      have hkk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
      have hr : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z rsl.len := ⟨Hk.1, by rw [hRl]; omega⟩
      try simp only [Hb', _root_.and_self, ↓reduceIte]
      list_elem ops (sint.nat k) as o
      iunfold shX at HX
      icases HX with ⟨Htx, Hops, Hkr⟩
      wp_apply wp_load_slice_index opsl (sint.Z k) ops _ o Hk.1 $$ [Hops] as Hops
      · iframe; ipureintro; exact Ho_lookup
      try wp_auto
      wp_apply (sync.tokJoinL.WaitGroup.wp_Add_of sync.WaitGroup.wp_Add
        (shSlot tx c.γ D opsl rsl ops sn.key qr.half (dhalf dr) kr.half (sint.nat k)) sharedN 2 wg_ptr
          (sint.nat k) _)
        $$ [Hwg H2] as ⟨Hwg, Hpend⟩
      · iframe
      rw [show n - sint.nat k = (n - (sint.nat k + 1)) + 1 by omega, List.range'_succ]
      icases BigSepL.bigSepL_cons.1 $$ Hel with ⟨Hel1, Hel⟩
      ihave HXs := (shX_half tx c.γ D opsl ops sn.key qr dr kr).1 $$ [Htx Hops Hkr]
      · unfold shX; iframe
      icases HXs with ⟨HXg, HX⟩
      ipersist j
      try wp_auto
      wp_apply (sync.tokJoinL.wp_fork sharedN 2 wg_ptr
        (shSlot tx c.γ D opsl rsl ops sn.key qr.half (dhalf dr) kr.half (sint.nat k)) _ _
        (fun _ _ => CoPset.mem_full)) $$ [Hpend] [Hel1 HXg]
      · iexact Hpend
      · iintro Hdone Hrest
        icases (threadTokFrom_lend12 h3).1 $$ Hrest with ⟨G1, G2, G3⟩
        iunfold shX at HXg
        icases HXg with ⟨Htxg, Hopsg, Hkg⟩
        (try wp_auto)
        (try simp only [Hb', _root_.and_self, ↓reduceIte])
        (try wp_auto)
        (try simp only [Hb', _root_.and_self, ↓reduceIte])
        wp_apply wp_load_slice_index opsl (sint.Z k) ops _ o Hk.1 $$ [Hopsg] as Hopsg
        · iframe; ipureintro; exact Ho_lookup
        (try wp_auto)
        have hoo := hok o (List.mem_of_getElem? Ho_lookup)
        wp_apply wp_runOp s tx c.γ qr.half (bbolt.TxView.ro D) false o sn kr.half hoo hoo.2.2.2.2.2 rfl
          (fun h => absurd h (by decide)) (fun _ => rfl) hv
          $$ [$Hsnap $Htxg $G2 Hkg] as %r ⟨G2, Hrd, %T', %rA, Htxg, Hr, %hT'⟩
        · unfold srvRd; iexists Rk, dirk, jk, γs; iframe Hsa Hkg
        iunfold srvRd at Hrd
        icases Hrd with ⟨%R', %d', %j', %γ', -, Hkg⟩
        obtain ⟨-, -, -, hro, -, hrA⟩ := hT'
        have hT := hro rfl
        subst hT
        rw [hkk]
        (try wp_auto)
        (try simp only [hr.1, hr.2, ↓reduceIte])
        (try wp_auto)
        wp_apply (sync.tokJoinL.WaitGroup.wp_Done_of sync.WaitGroup.wp_Done sharedN 2 wg_ptr
          (shSlot tx c.γ D opsl rsl ops sn.key qr.half (dhalf dr) kr.half (sint.nat k)))
          $$ [Hdone Hel1 Hr Htxg Hopsg Hkg] as Htok0
        · iframe Hdone
          unfold shSlot shX
          iexists r, rA
          rw [hkk]
          iframe
          ipureintro
          intro o' ho'
          rw [Ho_lookup] at ho'
          cases ho'
          exact hrA
        ihave Hrest := (threadTokFrom_lend12 h3).2 $$ [G1 G2 G3]
        · iframe
        ihave Htt := (threadTok_level0 (GF := GF)).2 $$ [Htok0 Hrest]
        · iframe
        iframe Htt
        try itrivial
      iintro H2
      (try wp_auto)
      wp_for_post
      have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
      iframe
      iexists (k + W64 1), _, qr.half, dhalf dr, kr.half
      rw [hk1]
      iframe
      isplitl [Hwg]
      · iapply sync.tokJoinL.ownAdder_wand $$ [] Hwg
        iintro H
        iapply shAcc_snoc tx c.γ D opsl rsl ops sn.key dq q.half qr dr kr (sint.nat k) hok (by omega) $$ H
      ipureintro
      exact ⟨by word, by word⟩
    · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
      cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
      have Hkn : sint.nat k = n := by rw [← hn]; word
      rw [Hkn]
      iclear Hel
      wp_apply (sync.tokJoinL.WaitGroup.wp_Wait_of sync.WaitGroup.wp_Wait sharedN 2
        wg_ptr _ _) $$ [$Hwg] as ⟨Hacc, -⟩
      (try wp_auto)
      unfold shAcc
      icases Hacc with ⟨%xs, %rsA, Hel, Hres, %hacc, Hw⟩
      ihave HXf := Hw $$ HX
      unfold shX
      icases HXf with ⟨Htx, Hops, Hkey⟩
      wp_apply wp_rollback tx c.γ (bbolt.TxView.ro D) $$ [Htx] as ⟨-, H1⟩
      · iframe Htx
      try isimp only [Bool.false_eq_true, ↓reduceIte] at H1
      try simp only [codeOK, codeErr]
      try wp_auto
      ihave Hrs := Hback $$ %xs %hacc.1 Hel
      have hrel := hacc.2
      rw [← Hon, List.take_length] at hrel
      iapply HΦ
      isplitl [Hdb Hcell Hkey]
      · try unfold srvShare
        iexists db
        iframe Hdb Hbolt Hgen Hcell Hkey
        iexists Rk, dirk, jk, γs; iexact Hsa
      isplitl [H1 H2 H3]
      · ihave H1 : levelTok 1 $$ [H1]
        · rw [← hγ.2]; iexact H1
        iapply (threadTokFrom_lend12 h3).2
        iframe
      iframe Hops
      iexists rsA
      isplitl [Hrs Hres]
      · unfold resultsOwn
        iexists xs
        iframe
      iintro %hgood
      unfold knownEv
      iexists es0 ++ [Ev.read tok τ], τ
      iframe Hdur Hτ
      ipureintro
      refine ⟨es0, ?_, by simp⟩
      unfold runTxnA
      rw [← hD.1]
      exact ResRel_good false D ops rsA hrel hgood.2.2
  · -- `Begin` failed: the cell back
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    try isimp only [Bool.false_eq_true, ↓reduceIte] at Hback
    icases Hback with ⟨H1, Hau⟩
    iapply (wp_ncfupd _ _ (by rfl))
    unfold ncfupd
    iintro Hnc
    ihave Hself := readAUOf_self c.γ _ $$ Hau
    imod Hself $$ Hnc with ⟨Hnc, %Dν, HP⟩
    iunfold readPost at HP
    icases HP with ⟨Hcell, -⟩
    imodintro
    iframe Hnc
    try simp only [codeOK, codeErr]
    try wp_auto
    iapply HΦ
    isplitl [Hdb Hcell Hkey]
    · try unfold srvShare
      iexists db
      iframe Hdb Hbolt Hgen Hcell Hkey
      iexists Rk, dirk, jk, γs; iexact Hsa
    isplitl [H1 H2 H3]
    · ihave H1 : levelTok 1 $$ [H1]
      · rw [← hγ.2]; iexact H1
      iapply (threadTokFrom_lend12 h3).2
      iframe
    iframe Hops
    iexists []
    isplitl
    · unfold resultsOwn
      iexists []
      isplitl; · iapply ownSlice_nil
      iapply BigSepL2.bigSepL2_nil.2; iempintro
    iintro %hgood
    exact absurd hgood.1 (by decide)

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

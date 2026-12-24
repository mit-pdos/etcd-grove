/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).

Strict M1 (2026-11-05): over mvcc's API (`Txn.Rev`/`Txn.Changes` at the transaction's dynamic
type; the ranges at the transaction's state, `kindState_append`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RangeCtx
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.executeTxn
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Get
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__StartSubTrace
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.executeRange
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__StopSubTrace
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnSizeOk
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.getPrevKV
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.put
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.deleteRange
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.ApiLemmas
public import Spec.fmt.ErrorfWrap

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.txn
  go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.storage.mvcc
open mvcc.api (MvccState MTxn MvccName)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

theorem txn.opSkel_put_et (s0 : List EtcdKv) (p : Loc) (o : OpFull) :
    txn.opSkel (GF := GF) s0 p (txn.putTxnOp o) = txn.putSkel p := by
  unfold txn.putTxnOp; split <;> (try split) <;> simp only [txn.opSkel]

theorem txn.opPath_put_et (s0 : List EtcdKv) (o : OpFull) : txn.opPath s0 (txn.putTxnOp o) = [] := by
  unfold txn.putTxnOp; split <;> (try split) <;> simp only [txn.opPath]

theorem txn.opIsGet_put_et (o : OpFull) : txn.opIsGet (txn.putTxnOp o) = false := by
  unfold txn.putTxnOp; split <;> (try split) <;> simp only [txn.opIsGet]

/-- A put of the run finds the previous key-value it needs. -/
theorem txn.opOk_put_et (s0 : List EtcdKv) (r : w64) (s : List EtcdKv) (o : OpFull)
    (h : txn.OpOk false s0 r s (txn.putTxnOp o)) :
    txn.needsPrev o = true → (mvcc.findKey o.key s).isSome := by
  intro hn
  unfold txn.putTxnOp at h
  unfold txn.needsPrev at hn
  cases hv : o.ignoreValue <;> cases hl : o.ignoreLease <;>
    simp only [hv, hl, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_self] at h hn <;>
    simp only [txn.OpOk, txn.IgnOk, Bool.false_eq_true, false_and, or_false] at h <;> exact h

/-- (S1b) A put of the run within the bound: its key, and its value unless it keeps the stored one. -/
theorem txn.putTxnOp_putsLe {N : Nat} (o : OpFull) (h : (txn.putTxnOp o).putsLe N) :
    o.key.length ≤ N ∧ (o.ignoreValue = false → o.val.length ≤ N) := by
  unfold txn.putTxnOp at h
  cases hv : o.ignoreValue <;> cases hl : o.ignoreLease <;>
    simp only [hv, hl, Bool.false_eq_true, ↓reduceIte, TxnOp.putsLe] at h <;>
    first | exact ⟨h.1, fun _ => h.2⟩ | exact ⟨h, fun h' => by cases h'⟩

theorem txn.responseOpIs_put_et (skip : Bool) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv) (p w r : Loc)
    (o : OpFull) :
    ⊢ ⌜p ≠ null⌝ -∗
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty) #w :
          GoInterface) -∗
      structFieldRef etcdserverpb.ResponseOp_ResponsePut go!"ResponsePut" w ↦□ r -∗
      (∃ (rev : w64) (prev : Option EtcdKv), txn.putResponseIs (GF := GF) r rev prev ∗
        ⌜prev = none ∨ prev = mvcc.findKey o.key s⌝) -∗
      txn.responseOpIs skip s0 rv s p (txn.putTxnOp o) .put := by
  iintro %Hp #Hu #Hw #⟨%rev, %prev, #Hr, %Hprev⟩
  unfold txn.putTxnOp
  split <;> (try split) <;>
  · unfold txn.responseOpIs
    imodintro
    isplitl []; · ipureintro; exact Hp
    iexists _, w, r
    iframe Hu
    isplitl []; · ipureintro; rfl
    iframe Hw
    iexists rev, prev
    iframe Hr
    ipureintro; exact Hprev

theorem txn.opsSkel_match_et (s0 : List EtcdKv) (ps : List Loc) (ts es : List TxnOp) (b : Bool) :
    (match b with
      | true => txn.opsSkel (GF := GF) s0 ps ts
      | false => txn.opsSkel s0 ps es) ⊢ txn.opsSkel s0 ps (if b then ts else es) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> iintro H <;> iexact H

theorem txn.opOk_txn_et (s0 : List EtcdKv) (r : w64) (s : List EtcdKv) (cs : List CmpModel)
    (ts es : List TxnOp) (h : txn.OpOk false s0 r s (.txn cs ts es)) :
    txn.OpsOk false s0 r s (if cs.all (cmpHolds s0) then ts else es) := by
  simp only [txn.OpOk] at h
  cases hb : cs.all (cmpHolds s0) <;> rw [hb] at h <;> simpa using h

theorem txn.opLeases_txn_et (s0 : List EtcdKv) (cs : List CmpModel) (ts es : List TxnOp) :
    txn.opLeases s0 (.txn cs ts es) = txn.opsLeases s0 (if cs.all (cmpHolds s0) then ts else es) := by
  simp only [txn.opLeases]
  cases cs.all (cmpHolds s0) <;> rfl

theorem txn.respsSkel_et (s0 : List EtcdKv) (r : Loc) (cs : List CmpModel) (ts es : List TxnOp)
    (sl : GoSlice) (ps : List Loc) :
    structFieldRef etcdserverpb.TxnResponse go!"Responses" r ↦□ sl ∗ sl ↦*□ ps ∗
      (match cs.all (cmpHolds s0) with
        | true => txn.opsSkel (GF := GF) s0 ps ts
        | false => txn.opsSkel s0 ps es) ⊢
    txn.respsSkel s0 r (({ cmps := cs, thenOps := ts, elseOps := es } : TxnModel).branch
      (txn.txnOk s0 { cmps := cs, thenOps := ts, elseOps := es })) := by
  iintro ⟨#Hr, #Hs, H⟩
  unfold txn.respsSkel TxnModel.branch txn.txnOk
  iexists sl, ps
  iframe Hr Hs
  iapply txn.opsSkel_match_et $$ H

/-- A nested transaction's response from its skeleton's fields and its responses. -/
theorem txn.responseOpIs_txn_et (skip : Bool) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv) (p w r h : Loc)
    (cs : List CmpModel) (ts es : List TxnOp) (rs : List TxnOpResult) :
    ⊢ ⌜p ≠ null⌝ -∗
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseTxn.ty) #w :
          GoInterface) -∗
      structFieldRef etcdserverpb.ResponseOp_ResponseTxn go!"ResponseTxn" w ↦□ r -∗ ⌜r ≠ null⌝ -∗
      structFieldRef etcdserverpb.TxnResponse go!"Header" r ↦□ h -∗ ⌜h ≠ null⌝ -∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ (W64 0 : w64) -∗
      structFieldRef etcdserverpb.TxnResponse go!"Succeeded" r ↦□ (cs.all (cmpHolds s0)) -∗
      txn.respsIs skip s0 rv s r (if cs.all (cmpHolds s0) then ts else es) rs -∗
      txn.responseOpIs (GF := GF) skip s0 rv s p (.txn cs ts es) (.txn (cs.all (cmpHolds s0)) rs) := by
  iintro %Hp #Hu #Hw %Hr #Hh %Hhn #Hrev #Hs #Hresps
  iunfold txn.respsIs at Hresps
  icases Hresps with ⟨%sl, %ps, #Hrs, #Hps, #Hops⟩
  unfold txn.responseOpIs
  imodintro
  isplitl []; · ipureintro; exact Hp
  iexists w, r
  iframe Hu Hw
  isplitl []; · ipureintro; exact Hr
  iexists h, sl, ps
  iframe Hh Hrev Hs Hrs Hps
  isplitl []; · ipureintro; exact Hhn
  cases cs.all (cmpHolds s0) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> iexact Hops

/-- A range of a transaction at a revision the store has, at a context that may be done: the response, or
the context's error (`fmt.Errorf`'s, `mvcc.ctxErrorf`). -/
theorem txn.rangeResult_txn_or_err_et (resp : Loc) (err : GoInterface) (log : mvcc.Log) (rev : w64)
    (crev : Int) (o : OpFull) (hle : sint.Z o.base.rev ≤ sint.Z rev)
    (hcrev : crev ≤ sint.Z (mvcc.rangeRev rev o.base.rev))
    (hset : o.base.sortSet = decide (o.sortOrder ≠ W64 0 ∨ o.sortTarget ≠ W64 0)) :
    rangeResult (GF := GF) resp err log rev crev o true ⊢
      (⌜err = GoInterface.nil⌝ ∗
        ∃ (kvs : List EtcdKv) (more : Bool),
          rangeResponseIs resp rev kvs more
            (W64 ((rangeIn (mvcc.stateAt log (sint.nat (mvcc.rangeRev rev o.base.rev))) o).length : Int)) ∗
          ⌜(∃ kvs', rangeKvsOk o (rangeSel (mvcc.stateAt log (sint.nat (mvcc.rangeRev rev o.base.rev))) o) kvs' ∧
            kvs = kvs'.map (leaseZ (fastKeysOnly o))) ∧
            (sint.Z o.base.limit < 2 ^ 63 - 1 → more =
              (!o.base.countOnly && srvMore o (rangeSel (mvcc.stateAt log (sint.nat (mvcc.rangeRev rev o.base.rev))) o)))⌝) ∨
        mvcc.ctxErrorf err := by
  iintro #H
  ihave #H2 := H
  iunfold rangeResult at H2
  icases H2 with (⟨%Hf, -⟩ | ⟨-, #He⟩ | ⟨%Hok, -⟩ | ⟨%Hc, -⟩)
  · omega
  · iright; iapply mvcc.rangeKeysErr_ctxErrorf _ $$ He
  · ileft
    iapply rangeResult_txn resp err log rev crev o hle hset (Or.inl Hok.2.1) $$ H
  · -- (M2, S1) the revision read is not compacted
    exfalso; omega

/-- **What a get of the run reads**: a read transaction's get the committed log at the revision it names (one the
store has), a write transaction's (which names none) the transaction's state. -/
theorem txn.getReads_et (k : MTxn) (X : List mvcc.Change) (o : OpFull) (hreach : txn.Reach k.state)
    (hX : txn.MTxn.isRead k = true → X = [])
    (hr : txn.MTxn.isRead k = true → sint.Z o.base.rev ≤ (k.state.rev : Int) ∧
      (0 < sint.Z o.base.rev → k.state.crev ≤ sint.Z o.base.rev))
    (hw : txn.MTxn.isRead k = false → o.base.rev = W64 0) :
    sint.Z o.base.rev ≤ sint.Z (txn.MTxn.append k X).readRev ∧
      (txn.MTxn.append k X).state.crev ≤ sint.Z (mvcc.rangeRev (txn.MTxn.append k X).readRev o.base.rev) ∧
      mvcc.stateAt (txn.MTxn.append k X).readLog
          (sint.nat (mvcc.rangeRev (txn.MTxn.append k X).readRev o.base.rev)) =
        (if txn.MTxn.isRead k then logRead k.state.log o.base.rev
          else mvcc.applyChanges (W64 (k.state.log.length : Int)) (txn.mstate k) X) := by
  have hreach' : txn.Reach (txn.MTxn.append k X).state := by rw [txn.MTxn.append_state]; exact hreach
  have hcr := txn.crev_le_readRev _ hreach'
  have h0r := txn.readRev_nonneg _ hreach'
  have hks : kindState (txn.MTxn.append k X) = _ := txn.kindState_append k X hreach hX
  unfold kindState at hks
  have h00 : sint.Z (W64 0 : w64) = 0 := by decide
  cases hk : txn.MTxn.isRead k with
  | false =>
    have h0 := hw hk
    have hRR : mvcc.rangeRev (txn.MTxn.append k X).readRev o.base.rev = (txn.MTxn.append k X).readRev := by
      unfold mvcc.rangeRev; rw [h0, h00]; simp
    rw [hRR, h0, h00]
    exact ⟨h0r, hcr, hks⟩
  | true =>
    obtain ⟨h1, h2⟩ := hr hk
    rw [txn.MTxn.append_read k X hk] at hcr h0r hks ⊢
    cases k with
    | write σ pend => simp [txn.MTxn.isRead] at hk
    | read σ =>
      have h3 := hreach.2
      simp only [mvcc.api.MTxn.state, mvcc.api.MTxn.readRev, mvcc.api.MTxn.readLog, txn.mstate] at *
      have hrv : sint.Z (W64 (σ.rev : Int)) = (σ.rev : Int) := by unfold mvcc.api.MvccState.rev; word
      refine ⟨by omega, ?_, ?_⟩
      · unfold mvcc.rangeRev; split
        · exact hcr
        · exact h2 (by omega)
      · simp only [↓reduceIte]
        unfold mvcc.rangeRev logRead; split
        · rw [hks, hX hk, applyChanges_nil']
        · rfl

theorem txn.executeTxn.wp_proof
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hGet : traceutil.Get.spec (GF := GF) (hG := hG))
    (hStart : traceutil.Trace.StartSubTrace.spec (GF := GF) (hG := hG))
    (hExec : txn.executeRange.spec (GF := GF) (hG := hG))
    (hStop : traceutil.Trace.StopSubTrace.spec (GF := GF) (hG := hG))
    (hSize : PutRequest.PbModelSize.specShared (GF := GF) (hG := hG))
    (hPrev : txn.getPrevKV.spec (GF := GF) (hG := hG))
    (hPut : txn.put.spec (GF := GF) (hG := hG))
    (hDel : txn.deleteRange.spec (GF := GF) (hG := hG))
    (hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG))
    : txn.executeTxn.spec (GF := GF) (hG := hG) := by
  have hExec := txn.executeRange.spec_ctx hExec
  intro ctx cd nd lg γ trace te tw kt rt t pl rest tresp skip L wn
  dsimp only
  iloeb as IH generalizing %kt %rt %t %pl %rest %tresp
  wp_start as ⟨Htw, Htrc, #Hctx, #Hct, #Hnd, #Hrt, #Hpl, Hskel, #Hleases, #Hknown, Hown, %Hpre⟩
  icases txn.mvccTxn_shape hsh tw γ trace kt $$ Htw with ⟨%Hsh, Htw⟩
  obtain ⟨tyX, vX, rfl, hRevC, -, -, -, -, hChC, -⟩ := Hsh
  obtain ⟨hreach, hpre1, hwin, hpre3, hpre4, hfit⟩ := Hpre
  have Hpre := And.intro hpre1 (And.intro True.intro (And.intro hpre3 hpre4))
  iunfold txn.txnRequestIs at Hrt
  icases Hrt with ⟨%Hrtn, #Hrt⟩
  iunfold txn.txnFieldsIs at Hrt
  icases Hrt with ⟨%csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm, #Hs, #Hss, #Hsm, #Hf, #Hfs, #Hfm⟩
  iunfold txn.respsSkel at Hskel
  icases Hskel with ⟨%rsl, %rps, #Hrsp, #Hrsl, Hskel⟩
  ihave %Hplen := ownSlice_len _ _ _ $$ Hpl
  wp_auto
  wp_apply (hGet ctx (some trace)) $$ [$Hct] as %t ⟨%Htrace, %Hteq⟩
  subst t
  -- the branch the path's first verdict chooses
  generalize hs0 : mvcc.stateAfter kt.state.log = s0 at *
  generalize hok : txnOk s0 t = ok at *
  generalize hops : t.branch ok = ops at *
  have hp0 : (txnPath s0 t ++ rest)[(0 : Nat)]? = some ok := by
    simp [txnPath, hok]
  have hplpos : 0 < sint.Z pl.len := by
    have h1 := Hplen.1; simp [txnPath] at h1; word
  have Hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z pl.len := ⟨by decide, by word⟩
  simp only [Hb0, _root_.and_self, ite_true]
  wp_apply wp_load_slice_index pl (sint.Z (W64 0)) _ DFrac.discard ok (by decide) $$ [Hpl] as -
  · iframe Hpl; ipureintro; exact hp0
  wp_join iprop(∃ (bsl : GoSlice) (bps : List Loc), reqs_ptr ↦ bsl ∗ rt_ptr ↦ rt ∗
      bsl ↦*□ bps ∗ requestOpsIs bps ops) at (if: _ then _ else _) with [reqs rt]
      as ⟨%bsl, %bps, reqs, rt, #Hbs, #Hbm⟩
  · cases ok
    · wp_auto
      isplitl []; · ipureintro; rfl
      iexists fsl, fps
      iframe reqs rt Hfs
      rw [← hops]; simp only [TxnModel.branch, Bool.false_eq_true, ↓reduceIte]; iexact Hfm
    · wp_auto
      isplitl []; · ipureintro; rfl
      iexists ssl, sps
      iframe reqs rt Hss
      rw [← hops]; simp only [TxnModel.branch, ↓reduceIte]; iexact Hsm
  -- the loop over the branch's operations
  generalize hr : (W64 (kt.state.log.length : Int) : w64) = r at *
  generalize hst : txn.mstate kt = st at *
  have hpath : txnPath s0 t = ok :: opsPath s0 ops := by
    unfold txnPath; rw [hok, hops]
  rw [hpath] at Hplen
  ihave %Hbl := requestOpsIs_length bps ops $$ Hbm
  ihave %Hrl := opsSkel_length s0 rps ops $$ Hskel
  ihave %Hbsl := ownSlice_len _ _ _ $$ Hbs
  rename_i iv_ptr
  irename : (iv_ptr ↦ zero_val w64 : IProp GF) => iv
  ihave HI : iprop(∃ (n iv : w64) (rv : Loc) (plv : GoSlice) (x : Bool) (e : GoInterface),
      "i" ∷ i_ptr ↦ n ∗ "iv" ∷ iv_ptr ↦ iv ∗ "req" ∷ req_ptr ↦ rv ∗
      "txns" ∷ txns_ptr ↦ (W64 ((opsPath s0 (ops.take (sint.nat n))).length : Int) : w64) ∗
      "txnPath" ∷ txnPath_ptr ↦ plv ∗
      "#Hplv" ∷ plv ↦*□ (x :: (opsPath s0 (ops.drop (sint.nat n)) ++ rest)) ∗
      "err" ∷ err_ptr ↦ e ∗
      "Htw" ∷ mvcc.api.mvccTxn (interface.mkOk tyX vX) γ trace
        (txn.MTxn.append kt (srvOps s0 r st (ops.take (sint.nat n))).1) ∗
      "Htrc" ∷ traceutil.ownTrace trace te ∗
      "Hskel" ∷ opsSkel s0 (rps.drop (sint.nat n)) (ops.drop (sint.nat n)) ∗
      "#Hdone" ∷ responseOpsIs skip s0 r st (rps.take (sint.nat n)) (ops.take (sint.nat n))
        (execRes (txn.MTxn.isRead kt) (logRead kt.state.log) s0 r st (ops.take (sint.nat n))) ∗
      "#Hroc" ∷ (∃ cs : List EtcdPb.RespOpC, EtcdPb.respOpsRoC (rps.take (sint.nat n)) cs ∗
        ⌜EtcdPb.respOpsUfNil cs⌝) ∗
      "#Hknown" ∷ (if txn.MTxn.isRead kt then iprop(True) else leasesKnown L
        (mvcc.applyChanges r st (srvOps s0 r st (ops.take (sint.nat n))).1)) ∗
      "Hown" ∷ (⌜txn.MTxn.isRead kt = true⌝ ∨ lease.leaseOwnW (mvcc.api.mvccLeases γ) L
        (mvcc.pendItems kt.state.log (kt.pend ++ (srvOps s0 r st (ops.take (sint.nat n))).1)) wn) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.nat n ≤ ops.length⌝) $$ [i iv req txns txnPath err Htw Htrc Hskel Hown]
  · iexists W64 0, _, _, pl, ok, GoInterface.nil
    simp only [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.drop_zero, srvOps_nil,
      List.append_nil, txn.MTxn.append_nil]
    rw [show execRes (txn.MTxn.isRead kt) (logRead kt.state.log) s0 r st [] = [] by
      unfold execRes; split <;> rfl]
    iframe
    isplitl []
    · have hpl : txnPath s0 t ++ rest = ok :: (opsPath s0 ops ++ rest) := by rw [hpath]; rfl
      rw [← hpl]; iexact Hpl
    isplitl []
    · iapply responseOpsIs_nil
    isplitl []
    · iexists []
      isplitl []; · iapply txn.respOpsRoC_nil
      ipureintro; exact EtcdPb.respOpsUfNil_nil
    isplitl []
    · rw [applyChanges_nil']; iexact Hknown
    ipureintro; exact ⟨by decide, by omega⟩
  wp_for HI
  icases Hroc with ⟨%cs0, #Hroc, %Hcu0⟩
  wp_if_destruct
  · have hlt : sint.Z n < sint.Z bsl.len := by simpa using Hif
    have hnl : sint.nat n < ops.length := by
      have h1 := Hbsl.1; have h2 := Hbl; have h3 := Hn.1; word
    list_elem ops (sint.nat n) as op
    list_elem bps (sint.nat n) as rq
    list_elem rps (sint.nat n) as p
    have Hbn : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z bsl.len := ⟨Hn.1, hlt⟩
    simp only [Hbn, _root_.and_self, ite_true]
    wp_apply wp_load_slice_index bsl (sint.Z n) bps DFrac.discard rq Hn.1 $$ [Hbs] as -
    · iframe Hbs; ipureintro; exact Hrq_lookup
    icases (opsSkel_drop s0 rps ops (sint.nat n) p op Hp_lookup Hop_lookup).1 $$ Hskel with ⟨Hp, Hskel⟩
    ihave #Hrq := requestOpsIs_lookup bps ops (sint.nat n) rq op Hrq_lookup Hop_lookup $$ Hbm
    -- the facts of the step
    have hdropo := opsPath_drop s0 ops (sint.nat n) op Hop_lookup
    have htake := srvOps_take_succ s0 r st ops (sint.nat n) op Hop_lookup
    have hex := execRes_take_succ (txn.MTxn.isRead kt) (logRead kt.state.log) s0 r st ops (sint.nat n) op Hop_lookup
    have hokn := fun hw : txn.MTxn.isRead kt = false =>
      (opsOk_drop false s0 r _ ops (sint.nat n) op Hop_lookup).1
        (opsOk_drop' false s0 r st ops (sint.nat n) (Hpre.1.2 hw))
    have hwinn : txn.MTxn.isRead kt = false → txn.WinOp wn s0 r
        (mvcc.applyChanges r st (srvOps s0 r st (ops.take (sint.nat n))).1) op ∧
        txn.WinOps wn s0 r (mvcc.applyChanges r (mvcc.applyChanges r st (srvOps s0 r st (ops.take (sint.nat n))).1)
          (srvOp s0 r (mvcc.applyChanges r st (srvOps s0 r st (ops.take (sint.nat n))).1) op).1)
          (ops.drop (sint.nat n + 1)) := fun h =>
      (txn.winOps_drop wn s0 r _ ops (sint.nat n) op Hop_lookup).1
        (txn.winOps_drop' wn s0 r st ops (sint.nat n) (hwin.resolve_left (by simp [h])))
    have hmem : op ∈ ops := List.mem_of_getElem? Hop_lookup
    have hsn : sint.nat (n + W64 1) = sint.nat n + 1 := by word
    have hrl : sint.nat n < rps.length := by omega
    ihave %Hrsll := ownSlice_len _ _ _ $$ Hrsl
    have Hbr : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z rsl.len :=
      ⟨Hn.1, by have h1 := Hrsll.1; have h2 := Hrl; have h3 := Hn.1; word⟩
    generalize hstn : mvcc.applyChanges r st (srvOps s0 r st (ops.take (sint.nat n))).1 = stn at *
    simp only [Hbr, _root_.and_self, ite_true]
    wp_apply wp_load_slice_index rsl (sint.Z n) rps DFrac.discard p Hn.1 $$ [Hrsl] as -
    · iframe Hrsl; ipureintro; exact Hp_lookup
    cases op with
    | get o =>
      iunfold txn.opSkel at Hp
      icases Hp with ⟨%Hpn, #Hpbp, %w, %Hwn, #Hpw, Hw⟩
      icases requestOpIs_get rq o $$ Hrq with ⟨%Hrqn, %w', %rr, #Hrqw, #Hw'rr, #Hrr⟩
      ihave #Hrr2 := Hrr
      iunfold txn.rangeRequestIs at Hrr2
      icases Hrr2 with ⟨%Hrrn, %ksl, %esl, %k, %e0, %rev0, %limit, %order, %target, %ser, %ko, %co,
        %minM, %maxM, %minC, %maxC, #Hk, #Hks, #He, #Hes, -, #Hrev, -, -, -, -, -, -, -, -, -, %Ho, -⟩
      -- what the get reads
      obtain ⟨V, hV⟩ : ∃ V, V = (if txn.MTxn.isRead kt then logRead kt.state.log o.base.rev else stn) := ⟨_, rfl⟩
      have hres : execRes (txn.MTxn.isRead kt) (logRead kt.state.log) s0 r st (ops.take (sint.nat n + 1)) =
          execRes (txn.MTxn.isRead kt) (logRead kt.state.log) s0 r st (ops.take (sint.nat n)) ++
            [.range (rangeSel V o) (rangeIn V o).length] := by
        rw [hex, hV]; cases txn.MTxn.isRead kt <;> simp [getRes, srvOp_get]
      wp_auto
      wp_apply wp_bytes_to_string ksl k DFrac.discard $$ [$Hks] as -
      wp_apply wp_bytes_to_string esl e0 DFrac.discard $$ [$Hes] as -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl' ⟨Hfl, Hflc⟩
      wp_auto
      wp_apply (hStart trace te _) $$ [$Htrc Hfl Hflc] as Htrc
      · iunfold traceutil.ownFields
        iexists _
        iframe Hfl Hflc
        ipureintro
        exact traceutil.fieldsWf_cons_string _ _ _ (traceutil.fieldsWf_cons_string _ _ _
            (traceutil.fieldsWf_cons_string _ _ _ traceutil.fieldsWf_nil))
      wp_join (Q := fun v => iprop(
          (⌜v = executeVal⌝ ∗ ∃ (rr0 : Loc) (e1 : GoInterface), resp_ptr ↦ rr0 ∗ err_ptr ↦ e1 ∗
          txnWrite_ptr ↦ (interface.mkOk tyX vX : GoInterface) ∗ ctx_ptr ↦ GoInterface.ok ctx ∗ lg_ptr ↦ lg ∗
          tv_ptr ↦ w' ∗
          txns_ptr ↦ (W64 ((opsPath s0 (ops.take (sint.nat n))).length : Int) : w64) ∗
          mvcc.api.mvccTxn (interface.mkOk tyX vX) γ trace (txn.MTxn.append kt (srvOps s0 r st (ops.take (sint.nat n))).1) ∗
          traceutil.ownTrace trace te ∗
          (∃ rev : w64, if skip then rangeResponseIs rr0 rev [] false (W64 0)
            else ∃ (kvs : List EtcdKv) (more : Bool),
              rangeResponseIs rr0 rev kvs more (W64 ((rangeIn V o).length : Int)) ∗
              ⌜(∃ kvs', rangeKvsOk o (rangeSel V o) kvs' ∧ kvs = kvs'.map (leaseZ (fastKeysOnly o))) ∧
                (sint.Z o.base.limit < 2 ^ 63 - 1 → more = (!o.base.countOnly && srvMore o (rangeSel V o)))⌝) ∗
          ∃ c : EtcdPb.RangeRespC, EtcdPb.rangeRespRoC rr0 c ∗
            ⌜EtcdPb.respOpUfNil ⟨some (.range c), []⟩⌝) ∨
          (∃ e' : GoInterface, ⌜v = returnVal #()⌝ ∗ ⌜nd = false⌝ ∗
            txns_ptr ↦ (W64 0 : w64) ∗ err_ptr ↦ e' ∗
            txn.txnRangeErr e' ∗ mvcc.ctxErrorfAt go!"applyTxn: failed Range: " e' ∗
            mvcc.api.mvccTxn (interface.mkOk tyX vX) γ trace kt ∗ traceutil.ownTrace trace te)))
        with [resp err txnWrite ctx lg tv txns Htw Htrc]
      · -- the range, at the transaction's state
        have hsort : validSortTarget o := by
          cases hk : txn.MTxn.isRead kt
          · exact (by simpa only [OpOk, GetOk] using (hokn hk).1 : o.base.rev = W64 0 ∧ validSortTarget o).2
          · exact (Hpre.1.1 hk).2 o hmem
        have hX : txn.MTxn.isRead kt = true → (srvOps s0 r st (ops.take (sint.nat n))).1 = [] :=
          fun h => srvOps_gets_nil s0 r st _ (fun op hop => Hpre.2.2.1 h op (List.mem_of_mem_take hop))
        have hreach' : txn.Reach (txn.MTxn.append kt (srvOps s0 r st (ops.take (sint.nat n))).1).state := by
          rw [txn.MTxn.append_state]; exact hreach
        obtain ⟨hle, hcrv, hkst'⟩ := txn.getReads_et kt _ o hreach hX (fun hk => (Hpre.1.1 hk).1 o hmem)
          (fun hk => (by simpa only [OpOk, GetOk] using (hokn hk).1 : o.base.rev = W64 0 ∧ validSortTarget o).1)
        rw [hr, hst, hstn, ← hV] at hkst'
        ihave %Hset := rangeRequestIs_sortSet rr o $$ Hrr
        ihave #HrrAt := (txn.rangeRequestIs_at rr o).mp $$ Hrr
        wp_apply (hExec ctx cd nd lg (interface.mkOk tyX vX) γ trace te
            (txn.MTxn.append kt (srvOps s0 r st (ops.take (sint.nat n))).1) rr DFrac.discard o true)
          $$ [$Htw $Htrc $Hctx $Hct $Hnd $HrrAt] as %resp %err ⟨Htw, Htrc, -, #Hres, Hrh, #Hrti, %Hnd'⟩
        · ipureintro
          exact ⟨hreach', hsort⟩
        icases txn.rangeResult_txn_or_err_et resp err _ _ _ o hle hcrv Hset $$ Hres
          with (⟨%Herr, %kvs, %more, #Hresp, %Hkvs⟩ | #He)
        rotate_left
        · -- the context done: `fmt.Errorf`'s error, returned
          ihave %Hen := mvcc.ctxErrorf_ne_nil err $$ He
          have hndf : nd = false := by
            cases nd
            · rfl
            · exfalso
              rcases Hnd' rfl with h | h | h
              · exact Hen h
              · omega
              · omega
          ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
          · iPkgInit
          ihave ⟨%x, %Hx⟩ := mvcc.ctxErrorf_ok _ $$ He
          subst Hx
          wp_auto
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %asl ⟨Hasl, -⟩
          wp_auto
          -- `%w` of `rangeKeys`' error: no fact from Perennial's model (errorf-wrap)
          ihave #He2 := He
          iunfold mvcc.ctxErrorf at He2
          ihave #Hxs := go_etcd_io.etcd.cache.v3.ctxWrapErr_fmtErrorOk x $$ He2
          rw [show (go!"applyTxn: failed Range: %w" : GoString) = go!"applyTxn: failed Range: " ++ go!"%w" from rfl]
          wp_apply (hWrap go!"applyTxn: failed Range: " _ x (DFrac.own 1) (by decide))
            $$ [$Hfmt $Hasl $Hxs] as %e0 ⟨-, #Hw⟩
          ihave #He' : mvcc.ctxErrorf (GoInterface.ok e0) $$ []
          · iunfold mvcc.ctxErrorf
            iapply go_etcd_io.etcd.cache.v3.ctxWrapErr_wrap2 $$ Hw He2
          ihave #He'' := txn.txnRangeErr_intro e0 _ $$ He' Hw
          ihave #HeA : mvcc.ctxErrorfAt go!"applyTxn: failed Range: " (GoInterface.ok e0) $$ []
          · iapply mvcc.ctxErrorfAt_wrap $$ Hw He
          iright
          iexists (GoInterface.ok e0)
          isplitr
          · ipureintro; rfl
          isplitr
          · ipureintro; exact hndf
          iframe He'' HeA txns err Htrc
          iapply (txn.mvccTxn_append_read _ γ trace kt _ (Hpre.2.2.2 hndf)) $$ Htw
        subst Herr
        -- the reply frozen (its header's ids made read-only: a nested range's header is never filled)
        imod txn.rangeRespFz_intro resp GoInterface.nil $$ [Hrh Hrti] with #Hfz
        · iframe Hrh Hrti
        ihave ⟨%rc, #Hrc⟩ := txn.rangeRespRoC_of resp _ _ _ _ $$ [Hresp Hfz]
        · iframe Hresp Hfz
        wp_auto
        ileft
        isplitl []; · ipureintro; rfl
        iexists resp, GoInterface.nil
        iframe resp err txnWrite ctx lg tv txns Htw Htrc
        isplitl []
        · iexists (txn.MTxn.append kt (srvOps s0 r st (ops.take (sint.nat n))).1).readRev
          try simp only [Bool.false_eq_true, ↓reduceIte]
          iexists kvs, more
          rw [hkst'] at Hkvs
          rw [hkst']
          iframe Hresp
          ipureintro; exact Hkvs
        iexists rc; iexact Hrc
      · -- header-only
        iapply wp_fupd
        wp_apply (hRevC γ trace _) $$ [$Htw] as Htw
        wp_apply (hChC γ trace _) $$ [$Htw] as %chs ⟨Htw, %Hchs⟩
        wp_join iprop(∃ rv : w64, rev_ptr ↦ rv) with [rev] as ⟨%rv, rev⟩
        ihave %Hrn := typedPointsto_not_null _ _ _ $$ «$r0»
        ihave %Hhn := typedPointsto_not_null _ _ _ $$ «$v0»
        iStructNamedPrefix «$r0» "R"
        iStructNamedPrefix «$v0» "H"
        ipersist RHeader
        ipersist RKvs
        ipersist RMore
        ipersist RCount
        ipersist HRevision
        -- the literals' hidden cells into protobuf's invariant, the header's ids read-only (#81 R-W D6')
        ipersist HClusterId
        ipersist HMemberId
        ipersist HRaftTerm
        ipersist HLeaderId
        ihave Hu1 : (slice.nil ↦* ([] : List w8)) $$ []
        · iapply ownSlice_nil
        ihave Hu2 : (slice.nil ↦* ([] : List w8)) $$ []
        · iapply ownSlice_nil
        imod pbMsg_alloc etcdserverpb.RangeResponse _ _ _ _ [] _ (ufWire_nil _)
          $$ [Rstate RsizeCache RunknownFields Hu1] with #Hpb1
        · iframe
        imod pbMsg_alloc etcdserverpb.ResponseHeader _ _ _ _ [] _ (ufWire_nil _)
          $$ [Hstate HsizeCache HunknownFields Hu2] with #Hpb2
        · iframe
        ihave #Hrr0 : rangeResponseIs «$r0_ptr» rv [] false (W64 0) $$ []
        · iunfold rangeResponseIs
          isplitl []; · ipureintro; exact Hrn
          iexists «$v0_ptr», slice.nil, []
          rw [show (W64 0 : w64) = 0 from rfl]
          iframe RHeader HRevision RKvs RMore RCount
          isplitl []; · ipureintro; exact Hhn
          isplitl []; · iapply ownSlice_nil
          iapply kvsIs_nil
        ihave #Hfz : txn.rangeRespFz «$r0_ptr» GoInterface.nil $$ []
        · iunfold txn.rangeRespFz
          iright
          isplitl []
          · iunfold txn.rangeRespRt
            iframe Hpb1
            iexists «$v0_ptr», slice.nil, [], []
            iframe RHeader Hpb2 RKvs
            isplitl []; · iapply ownSlice_nil
            isplitl []
            · iapply BigSepL2.bigSepL2_nil.2; itrivial
            ipureintro; intro k hk; cases hk
          iexists «$v0_ptr», _, _, _, _
          iframe RHeader HClusterId HMemberId HRaftTerm HLeaderId
        ihave ⟨%rc, #Hrc⟩ := txn.rangeRespRoC_of «$r0_ptr» _ _ _ _ $$ [Hrr0 Hfz]
        · iframe Hrr0 Hfz
        imodintro
        ileft
        isplitl []; · itrivial
        iexists «$r0_ptr», e
        iframe resp err txnWrite ctx lg tv txns Htw Htrc
        isplitl []
        · iexists rv
          iexact Hrr0
        iexists rc; iexact Hrc
      iintro (⟨%Hv0, %rr0, %e1, resp, err, txnWrite, ctx, lg, tv, txns, Htw, Htrc, ⟨%rev1, Hrr0⟩, %rc, #Hrc, %Hrcu⟩ | ⟨%e', %Hv0, %Hndf, txns, err, #He', #HeA, Htw, Htrc⟩)
      rotate_left
      · -- the context error, returned, with the responses so far (read-only: `roRespsRd`)
        subst Hv0
        have hro : txn.MTxn.isRead kt = true := Hpre.2.2.2 Hndf
        have hg : ops.all opIsGet = true := by
          rw [List.all_eq_true]; intro op hop; exact Hpre.2.2.1 hro op hop
        ihave Hsk : opsSkel s0 (rps.drop (sint.nat n)) (ops.drop (sint.nat n)) $$ [Hw Hskel]
        · iapply (opsSkel_drop s0 rps ops (sint.nat n) p (.get o) Hp_lookup Hop_lookup).2
          iframe Hskel
          iunfold opSkel
          isplitl []; · ipureintro; exact Hpn
          iframe Hpbp
          iexists w
          isplitl []; · ipureintro; exact Hwn
          iframe Hpw Hw
        imod txn.roOps_splitPart skip s0 r st rps ops _ cs0 (sint.nat n) hg $$ Hdone Hroc Hsk with ⟨#Hro, #Hprt⟩
        wp_auto
        wp_for_post
        iapply HΦ
        iframe Htrc
        iright
        iframe He' HeA
        isplitr
        · ipureintro; exact Hndf
        isplitl [Htw]
        · iexact Htw
        isplitl
        · iunfold roRespsRd
          iexists rsl, rps
          iframe Hrsp Hrsl Hro
        · iunfold txn.respsPartRt
          iexists rsl, rps
          iframe Hrsp Hrsl Hprt
      subst Hv0
      wp_auto
      ipersist Hw
      icases Hrr0 with #Hrr0
      wp_apply (hStop trace te slice.nil) $$ [$Htrc] as Htrc
      · iapply traceutil.ownFields_nil
      have hpathn : opPath s0 (.get o) = [] := opPath_nontxn s0 _ (by intros; simp)
      have hchn : (srvOp s0 r stn (.get o)).1 = [] := by rw [srvOp_get]
      wp_for_post
      iframe
      iexists n + W64 1, n, rq, plv, x, e1
      rw [hsn, opsPath_take_succ s0 ops _ _ Hop_lookup, hpathn, List.append_nil, htake, hchn,
        List.append_nil]
      rw [show opsPath s0 (ops.drop (sint.nat n)) = opsPath s0 (ops.drop (sint.nat n + 1)) by
        rw [hdropo, hpathn, List.nil_append]]
      iframe
      iframe Hplv
      simp only
      rw [hstn]
      isplitl []
      · rw [hres, List.take_add_one, Hp_lookup, List.take_add_one, Hop_lookup]
        simp only [Option.toList_some]
        iapply responseOpsIs_snoc
        iframe Hdone
        rw [hstn]
        unfold responseOpIs
        imodintro
        isplitl []; · ipureintro; exact Hpn
        iexists _, w, rr0
        iframe Hpw
        isplitl []; · ipureintro; rfl
        iframe Hw
        iexists rev1
        iexact Hrr0
      isplitl []
      · rw [List.take_add_one, Hp_lookup]
        simp only [Option.toList_some]
        iexists cs0 ++ [⟨some (.range rc), []⟩]
        isplitl []
        · iapply txn.respOpsRoC_snoc
          isplitl []; · iexact Hroc
          iapply txn.respOpRoC_range p w rr0 rc $$ %Hpn Hpbp %Hwn Hpw Hw Hrc
        ipureintro; exact EtcdPb.respOpsUfNil_snoc _ _ Hcu0 Hrcu
      isplitl []
      · iexact Hknown
      ipureintro; exact ⟨by word, by omega⟩
    | delete o =>
      iunfold txn.opSkel at Hp
      icases Hp with ⟨%Hpn, #Hpbp, %w, %Hwn, #Hpw, Hw⟩
      icases requestOpIs_delete rq o $$ Hrq with ⟨%Hrqn, %w', %dr, #Hrqw, #Hw'dr, #Hdr⟩
      have hro : txn.MTxn.isRead kt = false := by
        cases h : txn.MTxn.isRead kt
        · rfl
        · have := Hpre.2.2.1 h _ hmem; simp [txn.opIsGet] at this
      have hnd : nd = true := by
        cases nd
        · exact absurd (Hpre.2.2.2 rfl) (by simp [hro])
        · rfl
      subst hnd
      obtain ⟨σ, pend, rfl⟩ : ∃ σ pend, kt = .write σ pend := by
        cases kt with
        | read σ => simp [txn.MTxn.isRead] at hro
        | write σ pend => exact ⟨σ, pend, rfl⟩
      simp only [txn.MTxn.isRead, txn.MTxn.append, txn.mstate, mvcc.api.MTxn.state,
        mvcc.api.MTxn.pend, execRes_false, Bool.false_eq_true, ↓reduceIte] at hr hst hs0 ⊢
      have hps : pendState σ.log (pend ++ (srvOps s0 r st (ops.take (sint.nat n))).1) = stn := by
        rw [pendState_append, hr, hst, hstn]
      have hdel1 := srvOp_delete s0 r stn o
      rw [hdel1] at htake
      have hdl : (delChanges stn o).length = (rangeIn stn o).length := by simp [delChanges]
      wp_auto
      icases Hown with (%Hro | Hown)
      · cases Hro
      have hwd : lease.winDrops wn (mvcc.pendItems σ.log (pend ++ (srvOps s0 r st (ops.take (sint.nat n))).1))
          (txn.delSelOf o) := by
        show lease.winDrops wn (mvcc.leaseItemsOf (pendState σ.log _)) _
        rw [hps]; exact (hwinn hro).1
      wp_apply (hDel ctx cd true (interface.mkOk tyX vX) γ trace te σ _ dr o L wn)
        $$ [$Hctx $Htw $Htrc $Hdr $Hown] as %dresp %derr ⟨Htrc, Hout⟩
      · simp only [↓reduceIte]
        iframe Hnd
        isplitl []
        · ipureintro; exact hreach
        ipureintro; exact hwd
      rw [hps]
      icases Hout with (⟨%Herr, Htw, #Hdresp, Hdh, #Hdrt, Hown⟩ | ⟨%Hc, -⟩)
      rotate_left
      · exact Hc.elim
      subst Herr
      imod txn.delRangeRespRoC_of dresp _ _ _ $$ [Hdh] with ⟨%dc, #Hdc, %Hrcu⟩
      · iframe Hdresp Hdrt Hdh
      iapply wp_fupd
      wp_auto
      ipersist Hw
      imodintro
      wp_for_post
      iframe
      iexists n + W64 1, n, rq, plv, x, e
      rw [hsn, opsPath_take_succ s0 ops _ _ Hop_lookup,
        opPath_nontxn s0 _ (by intros; simp), List.append_nil, htake]
      rw [show opsPath s0 (ops.drop (sint.nat n)) = opsPath s0 (ops.drop (sint.nat n + 1)) by
        rw [hdropo, opPath_nontxn s0 _ (by intros; simp), List.nil_append]]
      iframe
      iframe Hplv
      simp only
      rw [applyChanges_append, hstn]
      isplitl [Htw]
      · rw [← List.append_assoc]; iexact Htw
      isplitl []
      · rw [List.take_add_one, Hp_lookup, List.take_add_one, Hop_lookup]
        simp only [Option.toList_some]
        iapply responseOpsIs_snoc
        iframe Hdone
        rw [hstn]
        unfold responseOpIs
        imodintro
        isplitl []; · ipureintro; exact Hpn
        iexists _, w, dresp
        iframe Hpw
        isplitl []; · ipureintro; rfl
        iframe Hw
        iexists _
        iexact Hdresp
      isplitl []
      · rw [List.take_add_one, Hp_lookup]
        simp only [Option.toList_some]
        iexists cs0 ++ [⟨some (.delRange dc), []⟩]
        isplitl []
        · iapply txn.respOpsRoC_snoc
          isplitl []; · iexact Hroc
          iapply txn.respOpRoC_delRange p w dresp dc $$ %Hpn Hpbp %Hwn Hpw Hw Hdc
        ipureintro; exact EtcdPb.respOpsUfNil_snoc _ _ Hcu0 Hrcu
      isplitl []
      · iapply leasesKnown_delete $$ Hknown
      isplitl [Hown]
      · iright; try simp only [List.append_assoc]; iexact Hown
      ipureintro; exact ⟨by word, by omega⟩
    | txn cs ts es =>
      iunfold txn.opSkel at Hp
      icases Hp with ⟨%Hpn, #Hpbp, %w, %r0, %Hwn, #Hpw, #Hwr, %Hr0n, #Hpbr0, %h0, %sl0, %ps0, #Hh0, %Hh0n,
        #Hrev0, #Hpbh0, #Hids0, #Hsucc0, #Hrsp0, #Hps0, Hsk0⟩
      icases requestOpIs_txn rq cs ts es $$ Hrq with ⟨%Hrqn, %w', %rq', #Hrqw, #Hw'rq, #Hrq'⟩
      have hro : txn.MTxn.isRead kt = false := by
        cases h : txn.MTxn.isRead kt
        · rfl
        · have := Hpre.2.2.1 h _ hmem; simp [txn.opIsGet] at this
      have hnd : nd = true := by
        cases nd
        · exact absurd (Hpre.2.2.2 rfl) (by simp [hro])
        · rfl
      subst hnd
      obtain ⟨σ, pend, rfl⟩ : ∃ σ pend, kt = .write σ pend := by
        cases kt with
        | read σ => simp [txn.MTxn.isRead] at hro
        | write σ pend => exact ⟨σ, pend, rfl⟩
      simp only [txn.MTxn.isRead, txn.MTxn.append, txn.mstate, mvcc.api.MTxn.state,
        mvcc.api.MTxn.pend, execRes_false, Bool.false_eq_true, ↓reduceIte] at hr hst hs0 ⊢
      wp_auto
      have hps : pendState σ.log (pend ++ (srvOps s0 r st (ops.take (sint.nat n))).1) = stn := by
        rw [pendState_append, hr, hst, hstn]
      rw [opPath_txn] at hdropo
      ihave %Hpll := ownSlice_len _ _ _ $$ Hplv
      ihave %Hplw := ownSlice_wf _ _ _ $$ Hplv
      rw [hdropo] at Hpll
      have hTlen := txnPath_length s0 { cmps := cs, thenOps := ts, elseOps := es }
      have hlen1 : 1 ≤ sint.Z plv.len := by
        simp only [List.length_cons, List.length_append] at Hpll; word
      simp only [show (0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z plv.len ∧
        sint.Z plv.len ≤ sint.Z plv.cap) from ⟨by decide, hlen1, Hplw.2⟩, _root_.and_self, ite_true]
      ihave #Hsub := txn.slice_from plv _ (W64 1) ⟨by decide, hlen1⟩ $$ Hplv
      rw [hdropo, show sint.nat (W64 1) = 1 from rfl, List.drop_one, List.tail_cons, List.append_assoc]
      wp_auto
      ihave Hrsk := txn.respsSkel_et s0 r0 cs ts es sl0 ps0 $$ [Hsk0]
      · iframe Hrsp0 Hps0 Hsk0
      have hokT := txn.opOk_txn_et s0 r stn cs ts es (hokn hro).1
      have hsrv := srvOp_txn s0 r stn cs ts es
      rw [hsrv] at htake
      wp_apply IH $$ %(MTxn.write σ (pend ++ (srvOps s0 r st (ops.take (sint.nat n))).1)) %rq'
          %({ cmps := cs, thenOps := ts, elseOps := es } : TxnModel) %(slice.slice plv Bool (W64 1) plv.len)
          %(opsPath s0 (List.drop (sint.nat n + 1) ops) ++ rest) %r0 [Htw Htrc Hrsk Hown]
        as %napp %nerr ⟨Htrc, Hres⟩
      · simp only [txn.MTxn.isRead, txn.MTxn.append, txn.mstate, mvcc.api.MTxn.state,
          mvcc.api.MTxn.pend, Bool.false_eq_true, ↓reduceIte, hs0, hr]
        iframe Htw Htrc Hrsk Hctx Hct Hnd Hrq' Hsub
        rw [hps]
        iframe Hknown Hown
        isplitl []
        · iapply leasesOk_sub L _ _ ?_ $$ Hleases
          intro l hl
          apply opsLeases_mem s0 ops _ hmem
          rw [txn.opLeases_txn_et]; exact hl
        ipureintro
        refine ⟨hreach, ⟨fun h => by (cases h), fun _ => hokT⟩, Or.inr (txn.winOp_txn wn s0 r stn cs ts es (hwinn hro).1), ?_, ?_, ?_⟩
        · intro hro; cases hro
        · intro h; cases h
        · intro op hop
          have hb := hfit _ hmem
          simp only [TxnOp.putsLe] at hb
          unfold TxnModel.branch at hop
          split at hop
          · exact (TxnOp.opsPutsLe_iff _).1 hb.1 op hop
          · exact (TxnOp.opsPutsLe_iff _).1 hb.2 op hop
      icases Hres with (⟨%Hres, Htw, #Hresps, #Hrrt, #Hknown', Hown⟩ | ⟨%Hc, -⟩)
      rotate_left
      · cases Hc
      ihave ⟨%tc, #Htc, %Hrcu⟩ := txn.txnRespRoC_nested r0 h0 _ $$ %Hr0n Hpbr0 Hh0 %Hh0n Hrev0 Hpbh0 Hids0 Hsucc0 Hrrt
      obtain ⟨rfl, rfl, -⟩ := Hres
      simp only [txn.MTxn.isRead, txn.MTxn.append, txn.mstate, mvcc.api.MTxn.state,
        mvcc.api.MTxn.pend, execRes_false, Bool.false_eq_true, ↓reduceIte, hs0, hr]
      have hTl : (txnPath s0 { cmps := cs, thenOps := ts, elseOps := es }).length =
          nestedCount s0 { cmps := cs, thenOps := ts, elseOps := es } + 1 := hTlen
      generalize hnc : nestedCount s0 { cmps := cs, thenOps := ts, elseOps := es } = nc at hTl ⊢
      wp_auto
      have hL : nc + 2 ≤ sint.nat plv.len := by
        rw [← Hpll.1]; simp only [List.length_cons, List.length_append, hTl]; omega
      have hz : sint.Z (W64 (nc : Int) + W64 1) = nc + 1 := by
        have := Hplw.1; have : sint.Z plv.len < 2 ^ 63 := by word
        word
      have hzn : sint.nat (W64 (nc : Int) + W64 1) = nc + 1 := by
        have h2 : (sint.Z (W64 (nc : Int) + W64 1)).toNat = nc + 1 := by rw [hz]; omega
        exact h2
      have hle : sint.Z (W64 (nc : Int) + W64 1) ≤ sint.Z plv.len := by
        rw [hz]; have := Hpll.2; word
      simp only [show (0 ≤ sint.Z (W64 (nc : Int) + W64 1) ∧ sint.Z (W64 (nc : Int) + W64 1) ≤ sint.Z plv.len ∧
        sint.Z plv.len ≤ sint.Z plv.cap) from ⟨by omega, hle, Hplw.2⟩, _root_.and_self, ite_true]
      ihave #Hnew := txn.slice_from plv _ (W64 (nc : Int) + W64 1) ⟨by omega, hle⟩ $$ Hplv
      obtain ⟨y, hy⟩ := txn.drop_last (opsPath s0 (List.drop (sint.nat n + 1) ops) ++ rest) x
        (txnPath s0 { cmps := cs, thenOps := ts, elseOps := es })
      rw [hTl] at hy
      rw [hzn, hy]
      wp_auto
      have htk := opsPath_take_succ s0 ops (sint.nat n) _ Hop_lookup
      rw [opPath_txn] at htk
      have hcnt : W64 ((opsPath s0 (List.take (sint.nat n) ops)).length : Int) + (W64 (nc : Int) + W64 1) =
          W64 ((opsPath s0 (List.take (sint.nat n + 1) ops)).length : Int) := by
        rw [htk, List.length_append, hTl]
        simp only [W64, Int.natCast_add, Int.cast_ofNat_Int, BitVec.ofInt_add]
      rw [hcnt]
      wp_for_post
      iframe
      iexists n + W64 1, n, rq, slice.slice plv Bool (W64 (nc : Int) + W64 1) plv.len, y, e
      rw [hsn, htake]
      iframe
      iframe Hnew
      simp only
      rw [hps]
      isplitl [Htw]
      · rw [List.append_assoc]
        simp only [TxnModel.branch, txnOk]
        iexact Htw
      isplitl []
      · rw [List.take_add_one, Hp_lookup, List.take_add_one, Hop_lookup]
        simp only [Option.toList_some]
        iapply responseOpsIs_snoc
        iframe Hdone
        rw [hstn]
        iapply txn.responseOpIs_txn_et skip s0 r stn p w r0 h0 cs ts es _ $$ %Hpn Hpw Hwr %Hr0n Hh0 %Hh0n Hrev0
          Hsucc0
        simp only [TxnModel.branch, txnOk]
        iexact Hresps
      isplitl []
      · rw [List.take_add_one, Hp_lookup]
        simp only [Option.toList_some]
        iexists cs0 ++ [⟨some (.txn tc), []⟩]
        isplitl []
        · iapply txn.respOpsRoC_snoc
          isplitl []; · iexact Hroc
          iapply txn.respOpRoC_txn p w r0 tc $$ %Hpn Hpbp %Hwn Hpw Hwr Htc
        ipureintro; exact EtcdPb.respOpsUfNil_snoc _ _ Hcu0 Hrcu
      isplitl []
      · rw [show ∀ A B : List mvcc.Change, mvcc.applyChanges r st (A ++ B) = pendState σ.log (pend ++ A ++ B)
          from fun A B => by rw [List.append_assoc, pendState_append, hr, hst]]
        simp only [TxnModel.branch, txnOk]
        iexact Hknown'
      isplitl [Hown]
      · icases Hown with (%Hc | Hown)
        · cases Hc
        iright
        try simp only [List.append_assoc]
        simp only [TxnModel.branch, txnOk]
        iexact Hown
      ipureintro; exact ⟨by word, by omega⟩
    | _ =>
      -- a put (of any of the three kinds): `putTxnOp o`
      icases requestOpIs_put rq _ (by
          first
          | exact Or.inl ⟨_, _, _, rfl⟩
          | exact Or.inr (Or.inl ⟨_, _, rfl⟩)
          | exact Or.inr (Or.inr ⟨_, _, rfl⟩)) $$ Hrq
        with ⟨%Hrqn, %w', %pr, %o, %Hop, #Hrqw, #Hw'pr, #Hpr⟩
      rw [Hop] at Hop_lookup hokn htake hmem hdropo hwinn
      rw [Hop, txn.opSkel_put_et]
      iunfold txn.putSkel at Hp
      icases Hp with ⟨%Hpn, #Hpbp, %w, %Hwn, #Hpw, Hw⟩
      -- not the read-only wrapper: only a write transaction has puts
      have hro : txn.MTxn.isRead kt = false := by
        cases h : txn.MTxn.isRead kt
        · rfl
        · have := Hpre.2.2.1 h _ hmem; rw [txn.opIsGet_put_et] at this; cases this
      have hnd : nd = true := by
        cases nd
        · exact absurd (Hpre.2.2.2 rfl) (by simp [hro])
        · rfl
      subst hnd
      obtain ⟨σ, pend, rfl⟩ : ∃ σ pend, kt = .write σ pend := by
        cases kt with
        | read σ => simp [txn.MTxn.isRead] at hro
        | write σ pend => exact ⟨σ, pend, rfl⟩
      simp only [txn.MTxn.isRead, txn.MTxn.append, txn.mstate, mvcc.api.MTxn.state,
        mvcc.api.MTxn.pend, execRes_false, Bool.false_eq_true, ↓reduceIte] at hr hst hs0 ⊢
      ihave #Hpr2 := Hpr
      iunfold txn.putRequestIs at Hpr2
      icases Hpr2 with ⟨%Hprn, %ksl, %vsl, %k, %v0, %lease, %pk, %iv0, %il, #Hk, #Hks, -, -, -, -, -, -, -, %Ho, -⟩
      wp_auto
      wp_apply wp_bytes_to_string ksl k DFrac.discard $$ [$Hks] as -
      ihave #Hsz := txn.sizeOk_putReq hSize pr o $$ Hpr
      iunfold txn.sizeOk at Hsz
      wp_apply Hsz $$ [] as %sz -
      · itrivial
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl' ⟨Hfl, Hflc⟩
      wp_auto
      wp_apply (hStart trace te _) $$ [$Htrc Hfl Hflc] as Htrc
      · iunfold traceutil.ownFields
        iexists _
        iframe Hfl Hflc
        ipureintro
        exact traceutil.fieldsWf_cons_string _ _ _ (traceutil.fieldsWf_cons_string _ _ _
            (traceutil.fieldsWf_cons_int _ _ _ (.int _) _ traceutil.fieldsWf_nil))
      -- the write transaction
      have hps : pendState σ.log (pend ++ (srvOps s0 r st (ops.take (sint.nat n))).1) = stn := by
        rw [pendState_append, hr, hst, hstn]
      wp_apply (hPrev (interface.mkOk tyX vX) γ trace te (.write σ _) pr o) $$ [$Htw $Htrc $Hpr]
        as %pv ⟨Htw, Htrc, Hpv⟩
      · ipureintro; exact ⟨Htrace, hreach⟩
      simp only [txn.mstate]
      rw [hps]
      have hput1 := srvOp_putTxnOp s0 r stn o
      rw [hput1] at htake
      ihave #Hlo : leaseOk L (putLeaseOf o (mvcc.findKey o.key stn)) $$ []
      · iapply leaseOk_put L s0 stn o
        iframe Hknown
        iapply leasesOk_sub L _ _ (opsLeases_mem s0 ops _ hmem) $$ Hleases
      icases Hown with (%Hro | Hown)
      · cases Hro
      have hwp : Perennial.EtcdGrove.lease.winMove wn (mvcc.pendItems σ.log (pend ++ (srvOps s0 r st (ops.take (sint.nat n))).1))
          (mvcc.pendItems σ.log (pend ++ (srvOps s0 r st (ops.take (sint.nat n))).1 ++
            [putChangeOf o (mvcc.findKey o.key stn)])) := by
        have h1 := txn.winOp_put_et wn s0 r stn o (hwinn hro).1
        show Perennial.EtcdGrove.lease.winMove wn (mvcc.leaseItemsOf (pendState σ.log _)) (mvcc.leaseItemsOf (pendState σ.log _))
        rw [pendState_append σ.log _ [_], hps, hr]; exact h1
      wp_apply (hPut ctx cd (interface.mkOk tyX vX) γ trace te σ _ pr o pv L wn)
        $$ [$Hctx $Hct $Htw $Htrc $Hpr Hpv Hown] as %presp ⟨Htw, Htrc, #Hpresp, Hph, #Hprt, Hown⟩
      · rw [hps]
        iframe Hpv Hlo Hown
        isplitl []
        · ipureintro
          exact txn.opOk_put_et s0 r stn o (hokn hro).1
        ipureintro; exact ⟨hwp, txn.putTxnOp_putsLe o (hfit _ hmem)⟩
      rw [hps]
      ipersist Hw
      imod txn.putRespRoC_of presp _ _ $$ [Hph] with ⟨%pc, #Hpc, %Hrcu⟩
      · iframe Hpresp Hprt Hph
      wp_apply (hStop trace te slice.nil) $$ [$Htrc] as Htrc
      · iapply traceutil.ownFields_nil
      wp_for_post
      iframe
      iexists n + W64 1, n, rq, plv, x, e
      rw [hsn, opsPath_take_succ s0 ops _ _ Hop_lookup, txn.opPath_put_et, List.append_nil, htake]
      rw [show opsPath s0 (ops.drop (sint.nat n)) = opsPath s0 (ops.drop (sint.nat n + 1)) by
        rw [hdropo, txn.opPath_put_et, List.nil_append]]
      iframe
      iframe Hplv
      simp only
      rw [applyChanges_append, hstn]
      isplitl [Htw]
      · rw [← List.append_assoc]; iexact Htw
      isplitl []
      · rw [List.take_add_one, Hp_lookup, List.take_add_one, Hop_lookup]
        simp only [Option.toList_some]
        iapply responseOpsIs_snoc
        iframe Hdone
        rw [hstn]
        iapply txn.responseOpIs_put_et skip s0 r stn p w presp o $$ %Hpn Hpw Hw
        iexists _, _
        iframe Hpresp
        ipureintro
        cases o.base.prevKV
        · exact Or.inl rfl
        · exact Or.inr rfl
      isplitl []
      · rw [List.take_add_one, Hp_lookup]
        simp only [Option.toList_some]
        iexists cs0 ++ [⟨some (.put pc), []⟩]
        isplitl []
        · iapply txn.respOpsRoC_snoc
          isplitl []; · iexact Hroc
          iapply txn.respOpRoC_put p w presp pc $$ %Hpn Hpbp %Hwn Hpw Hw Hpc
        ipureintro; exact EtcdPb.respOpsUfNil_snoc _ _ Hcu0 Hrcu
      isplitl []
      · rw [show mvcc.applyChanges r stn [putChangeOf o (mvcc.findKey o.key stn)] =
            putKv r o.key (putValOf o (mvcc.findKey o.key stn)) (putLeaseOf o (mvcc.findKey o.key stn))
              stn from rfl]
        iapply leasesKnown_put $$ [Hknown Hlo]
        iframe Hknown Hlo
      isplitl [Hown]
      · iright; try simp only [List.append_assoc]; iexact Hown
      ipureintro; exact ⟨by word, by omega⟩
  · -- the end of the loop: every operation done
    have hge : ¬ sint.Z n < sint.Z bsl.len := by simpa using Hif
    have hnlen : sint.nat n = ops.length := by
      have h1 := Hbsl.1; have h2 := Hbl; have h3 := Hn.2; have h4 := Hn.1; word
    rw [hnlen, List.take_length, List.drop_length] at *
    rw [show rps.take ops.length = rps by rw [← Hrl, List.take_length]]
    iapply HΦ
    iframe Htrc
    ileft
    isplitl []
    · ipureintro; refine ⟨rfl, ?_, ?_⟩
      · unfold nestedCount; rw [hok, hops]
      · intro h; exact srvOps_gets_nil s0 r st ops (Hpre.2.2.1 h)
    iframe Htw Hown
    isplitl []
    · iunfold respsIs
      iexists rsl, rps
      iframe Hrsp Hrsl Hdone
    isplitl []
    · iunfold txn.respsRt
      iexists rsl, rps, cs0
      iframe Hrsp Hrsl Hroc
      ipureintro; exact Hcu0
    cases h : txn.MTxn.isRead kt
    · rw [txn.mstate_append kt _ h, hr, hst]
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hknown
    · simp only [↓reduceIte]; itrivial

end proof

end EtcdGrove
end Perennial

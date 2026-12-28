/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore__rev
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.TODO
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__Read
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.storeTxnCommon__Rev
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.metricsTxnWrite__End
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.metricsTxnWrite__Rev

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

theorem mvcc.watchableStore.rev.wp_proof
    (hTODO : traceutil.TODO.spec (GF := GF) (hG := hG))
    (hRead : mvcc.store.Read.spec (GF := GF) (hG := hG))
    (hRev : mvcc.storeTxnCommon.Rev.spec (GF := GF) (hG := hG))
    (hEnd : mvcc.metricsTxnWrite.End.spec (GF := GF) (hG := hG))
    (hReadB : mvcc.store.Read.specBare (GF := GF) (hG := hG))
    (hRevB : mvcc.metricsTxnWrite.Rev.specBare (GF := GF) (hG := hG))
    (hEndB : mvcc.metricsTxnWrite.End.specBare (GF := GF) (hG := hG)) :
    mvcc.watchableStore.rev.spec (GF := GF) (hG := hG) := by
  intro s st γ rt oa F
  wp_start as ⟨#Hws, Hrd, HoA, Hcb⟩
  iunfold mvcc.isWatchableStore at Hws
  iNamed Hws
  ihave #Htu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil $$ []
  · iPkgInit
  (try wp_auto)
  rw [method_unfold (t := go.GoType.PointerType readView.ty) (m := go!"Rev")]
  wp_auto
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply hTODO as %t ⟨%Ht, Htrc⟩
  (try wp_auto)
  rw [method_unfold (t := go.GoType.PointerType watchableStore.ty) (m := go!"Read")]
  wp_auto
  cases rt
  rotate_left
  -- a `Rev` slot's holder: the lock-only read transaction
  · iunfold mvcc.storeReaderB at Hrd
    icases Hrd with ⟨Hm1, Hm2, Hl0⟩
    simp only [mvcc.readerTicket]
    ihave Hcb := mvcc.readCbC_of γ.st F $$ Hcb
    wp_apply (hReadB st γ.st _ t oa (fun L _ => F L)) $$ [Hm1 Hm2 $Hl0 $Hs $HoA $Hcb]
      as %mw ⟨%log, %rev, %crev, Htx, %Hlen, HoA, %HoaL, HF⟩
    · isplitl
      · inext; iunfold mvcc.revSlot; iframe Hm1 Hm2
      isplitl
      · ipureintro; decide
      ipureintro; exact Ht
    (try wp_auto)
    icases mvcc.isTxnBare_rev _ _ _ _ _ _ _ $$ Htx with ⟨Htx, %Hrev⟩
    icases mvcc.isTxnBare_cert _ _ _ _ _ _ _ $$ Htx with ⟨Htx, #Hcert, %Hne⟩
    wp_apply (hRevB t mw st γ.st log rev crev) $$ [$Htx] as Htx
    (try wp_auto)
    wp_apply (hEndB t mw st γ.st log rev crev) $$ [$Htx] as ⟨Hsl, Hl0⟩
    (try wp_auto)
    iapply HΦ
    iunfold mvcc.revSlot at Hsl
    icases Hsl with ⟨Hm1, Hm2⟩
    isplitl [Hm1 Hm2 Hl0]
    · iunfold mvcc.storeReaderB
      simp only [named, mvcc.readerTicket]
      iframe Hm1 Hm2 Hl0
    iframe HoA
    iexists log
    iframe HF
    iframe #
    ipureintro
    exact ⟨Hne, Hrev, Hlen.1, Hlen.2, HoaL⟩
  simp only [mvcc.storeReaderB_false]
  imod ownToks_0 (GF := GF) γ.st.revs with Hnone
  ihave #Hs' := Hs
  iunfold mvcc.isStore at Hs'
  iNamedSuffix Hs' "S"
  imod mvcc.crevLb_neg γ.st.idx with #Hlbn
  ihave Hcb := mvcc.readCbC_of γ.st F $$ Hcb
  wp_apply (hRead st γ.st _ t 0 [[], []] true (-1) iprop(True) oa (fun L _ => F L))
      $$ [$Hs $Hrd $Hnone $Hc0S $Hlbn $Htrc $HoA $Hcb]
    as %mw ⟨%log, %rev, %crev, Htx, Htrc, -, -, -, -, %Hpre0, HoA, %HoaL, HF⟩
  · isplitr
    · iintro !>; itrivial
    ipureintro; exact Ht
  (try wp_auto)
  ihave Htx := mvcc.isTxnRead_ofT _ _ _ _ _ _ _ _ _ _ $$ [$Htx $Htrc]
  iunfold mvcc.isTxnRead at Htx
  iNamed Htx
  ihave #HtrT := Htr
  iunfold mvcc.storeTxnReadIs at HtrT
  iNamedSuffix HtrT "T"
  rw [method_unfold (t := go.GoType.PointerType metricsTxnWrite.ty) (m := go!"Rev")]; wp_call
  (try wp_auto)
  rw [method_unfold (t := go.GoType.PointerType txnReadWrite.ty) (m := go!"Rev")]; wp_call
  (try wp_auto)
  rw [method_unfold (t := go.GoType.PointerType storeTxnRead.ty) (m := go!"Rev")]; wp_call
  (try wp_auto)
  wp_apply (hRev (mvcc.txCommon tr) rev) $$ [$HrevT]
  (try wp_auto)
  ihave Htx : mvcc.isTxnRead mw st γ.st t log rev crev iprop(True) $$ [Hmw Htrw Hrd Hmu HrevMu Hti Htrc]
  · iunfold mvcc.isTxnRead
    iexists p, trw, tr, ti, rt, ranges
    iframe
    iframe #
  ihave Htx' : mvcc.isTxn mw st γ.st t (.read log rev) crev iprop(True) $$ [Htx]
  · simp only [mvcc.isTxn]; iexact Htx
  ihave Htx' := mvcc.isTxn_toEnd _ _ _ _ crev iprop(True) $$ Htx'
  ihave Hep : mvcc.txnEndPreH γ.st (.read log rev) $$ []
  · simp only [mvcc.txnEndPreH]; itrivial
  ihave Htx' := mvcc.isTxnEnd_Y_read _ _ _ _ _ _ crev iprop(True) iprop(True) $$ Htx'
  ihave Hx : mvcc.txnEndX γ.st (.read log rev) crev iprop(True) iprop(True) iprop(True) $$ []
  · simp only [mvcc.txnEndX]; itrivial
  wp_apply (hEnd t mw st γ.st (.read log rev) crev iprop(True) iprop(True) iprop(True) iprop(True)) $$ [$Htx' $Hep $Hx]
    as ⟨Hrd, -, -, -, -⟩
  (try wp_auto)
  iapply HΦ
  iframe Hrd HoA
  iexists log
  iframe HF
  withPhys_simp
  iframe HcertT
  ipureintro
  have hl := Hpre0.1.length_le
  exact ⟨HneT, HrevT, hl, by have := Hpre0.2.1; omega, HoaL⟩

end proof

end EtcdGrove
end Perennial

/-
Proof of `Spec/go_etcd_io/etcd/client/v3/watcher__Close.lean` (the watch slice's unit W-C).
Lean-first (no Rocq counterpart).
(etcd-io/etcd#19935) The loop joins the streams' close errors (`errors.Join(err, werr)`) unless
`errors.Is(err, context.Canceled)`: the accumulated error is kept in an error tree
(`closeErrTree`, `WatcherCloseErr.lean`) over which Perennial's `errors.Is` (`wp_Is_tree`) returns.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.watcher__Close
public import Spec.go_etcd_io.etcd.client.v3.watchGRPCStream__close
public import Spec.errors.JoinPtr
public import Proof.go_etcd_io.etcd.client.v3.WatcherCloseErr
public import Perennial.Proof.errors.Results

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

set_option maxHeartbeats 0 in
theorem watcher.Close.wp_proof
    (wp_close : watchGRPCStream.close.spec (GF := GF) (hG := hG))
    (wp_Join : errors.JoinPtr.spec (GF := GF) (hG := hG))
    (wp_Unwrap : errors.joinError.Unwrap.spec (GF := GF) (hG := hG)) :
    watcher.Close.spec (GF := GF) (hG := hG) := by
  intro V w
  wp_start as ⟨⟨%ce, #Hce, %Hcep⟩, #Hw⟩
  -- (#45) the target's description, which `errors.Is` takes
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #HtdC : (∃ m', descIs (GF := GF) (GoInterface.ok ce) m') $$ []
  · iapply isCtxErr_descIs
    iapply _root_.Perennial.context.isCtxErr_of_Canceled $$ Pctx Hce
  ihave #Hw' := Hw
  iunfold isClientWatcher at Hw'
  icases Hw' with ⟨%callSl, %vs, %Hwnn, #Hrem, #Hco, #Hvs, #Hok, #Hlg, #Hmu, #Hf, #Hlgok, %Hlgb⟩
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, HR⟩
  iunfold watcherMu at HR
  icases HR with ⟨%m, Hst, HM⟩
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hst]
  · inext; unfold watcherMu; iexists map.nil; iframe Hst; ileft; ipureintro; rfl
  have hptr : ∀ tii, GoInterface.ok ce = GoInterface.ok tii →
      _root_.Perennial.errors.IsPointerError tii := by
    intro tii h; cases h; exact Hcep
  icases HM with (%Hn | ⟨%M, HM, #HMs⟩)
  · subst Hn
    wp_func_lits
    wp_bind (App (App (Val (map.forRange _ _)) _) _)
    wp_call
    try simp only [show (null : Loc) = map.nil from rfl, _root_.decide_true]
    wp_auto
    iapply HΦ; itrivial
  · ihave #Hnil := closeErrTree_nil (GF := GF) (GoInterface.ok ce)
    wp_func_lits
    wp_bind (App (App (Val (map.forRange _ _)) _) _)
    iapply wp_map_for_range (fun (_ : List GoString) (_ : Int) => iprop(∃ (v : Loc) (e : GoInterface),
        wgs_ptr ↦ v ∗ err_ptr ↦ e ∗ closeErrTree (GoInterface.ok ce) e)) _ _ _ m M (DFrac.own 1) $$ HM
    iintro %keys %Hkeys
    isplitl [wgs err]
    · iexists _, _; iframe; iframe #
    isplitr
    · imodintro
      iintro %i %key %v ⟨%Hki, %Hmv⟩ ⟨%v0, %e, Hws, err, #Htr⟩
      wp_auto
      ihave ⟨%G, %HG, #HGg⟩ := BigSepM.bigSepM_lookup Hmv $$ HMs
      ihave #HGw := wgsGuard_elim V G callSl $$ [$Hf $HGg]
      rw [← HG.1]
      wp_apply wp_close V G callSl $$ [] as %werr #Hwe
      · iframe #
      cases werr with
      | nil =>
        wp_auto
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · ipureintro; rfl
        iexists _, e
        iframe; iframe #
      | ok wi =>
        wp_auto
        ihave #Htr' := Htr
        iunfold closeErrTree at Htr'
        icases Htr' with ⟨%S, #Htree, %hSe, %hty⟩
        wp_apply _root_.Perennial.errors.wp_Is_tree S (fun _ => True) e (GoInterface.ok ce) hptr hty
          $$ [] as %bIs -
        · iframe #; ipureintro; exact hSe
        cases bIs
        · wp_auto
          wp_apply wp_slice_literal (V := GoInterface) [e, GoInterface.ok wi]
          isplitr
          · ipureintro; rfl
          iintro %sl2 ⟨Hsl2, -⟩
          wp_apply wp_Join _ _ _ $$ Hsl2 as %e' ⟨-, Hj⟩
          icases Hj with (⟨%-, %Hall⟩ | ⟨%l, %s, %He', #Hjf, #Hjs⟩)
          · exact absurd (Hall (GoInterface.ok wi) (by simp)) (by simp)
          subst He'
          ihave #Htr2 := closeErrTree_join wp_Unwrap (GoInterface.ok ce) e (GoInterface.ok wi) l s _
            (fun c hc => by have h := (List.mem_filter.mp hc).1; simpa using h) hptr
            $$ [$Htr $Hwe $HtdC $Hjf $Hjs]
          unfold forMapPostcondition
          iright; ileft
          isplitr
          · ipureintro; rfl
          iexists _, _
          iframe; iframe #
        · wp_auto
          unfold forMapPostcondition
          iright; ileft
          isplitr
          · ipureintro; rfl
          iexists _, e
          iframe; iframe #
    iintro ⟨%v, %e, Hws, err, #Hse⟩ HM
    wp_auto
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial

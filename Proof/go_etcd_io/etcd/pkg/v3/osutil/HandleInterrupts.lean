/-
The proof of `osutil.HandleInterrupts` (`Spec/go_etcd_io/etcd/pkg/v3/osutil/HandleInterrupts.lean`). (p2-serveclients, 2026-12-28)

The channel `notifier` is a bag of `False` (`start_bag`): nobody sends on it, for `signal.Notify(notifier, SIGINT, SIGTERM)` is taken at
`os.signal.NotifyQuiet.spec os.signal.quietSigs` (no SIGINT or SIGTERM arrives; Rabia's `SigListen` does the same). So the goroutine's
receive gives `False`, and nothing after it (the handlers, `signal.Stop`, `Kill`) is reached.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.osutil.HandleInterrupts
public import Spec.go_etcd_io.etcd.client.pkg.v3.verify.Assert
public import Proof.os.signal.Spec

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil.Assumptions]

omit package_sem in
/-- A channel's `isChan` says it is not `nil` (of `os.Signal`). -/
theorem osutil.isChan_ne_nil_signal (ch : GoChan) (γ : ChanNames) :
    isChan (GF := GF) ch γ os.Signal ⊢ ⌜ch ≠ chan.nil⌝ := by
  rw [isChan_unseal]
  iintro H
  iNamed H
  ipureintro; exact Hnotnull

set_option goose.wp.extras true in
theorem osutil.HandleInterrupts.wp_proof
    (wp_Assert : verify.Assert.spec (GF := GF) (hG := hG))
    (wp_Notify : os.signal.NotifyQuiet.spec (GF := GF) (hG := hG) os.signal.quietSigs) :
    osutil.HandleInterrupts.spec (GF := GF) (hG := hG) := by
  intro lg
  wp_start as %hlg
  ihave #Hver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.verify $$ []
  · iPkgInit
  ihave #Hsig : isPkgInit (PROP := IProp GF) pkg_id.os.signal $$ []
  · iPkgInit
  try wp_auto
  have hnn : (!decide (lg = null)) = true := by simp [hlg]
  rw [hnn]
  wp_apply wp_Assert $$ [$Hver]
  try wp_auto
  wp_apply chan.wp_make2 (V := os.Signal) as %ch %γs ⟨#Hch, %Hcap, Hown⟩
  · ipureintro; decide
  imod start_bag (V := os.Signal) (fun _ => iprop(False)) _ ch γs (by simp) $$ Hch Hown with #Hbag
  try wp_auto
  wp_apply wp_slice_literal (V := os.Signal) (l := os.signal.quietSigs) _
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, _⟩
  try wp_auto
  ihave %Hnn := osutil.isChan_ne_nil_signal _ _ $$ Hch
  wp_apply (wp_Notify (List.cons_ne_nil _ _) _ _ _ Hnn) $$ [$Hsl] as -
  try wp_auto
  wp_apply wp_fork $$ [notifier]
  · try wp_auto
    wp_apply wp_bag_receive (t := _root_.Perennial.os.Signal.ty) γs ch (fun _ : os.Signal => iprop(False)) $$ [$Hbag] as %v Hv
    iexfalso; iexact Hv
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

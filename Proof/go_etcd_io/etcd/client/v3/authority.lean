/-
Proof of `Spec/go_etcd_io/etcd/client/v3/authority.lean` (item 5, client construction), over Perennial's
spec of `strings.SplitN` (2026-12-22; until then this repository's axiom `strings.SplitN.implOk`), whose
length premise is `plainEndpoint`'s bound. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.authority
public import Perennial.Spec.strings.SplitN

@[expose] public section

set_option linter.unusedSectionVars false
-- `wp_auto`'s free-variable annotation (`goose.wp.fvAnnot`) makes no progress on this function's
-- body (a Perennial tactic limitation; `notes/STATUS.md`, item 5): off here.
set_option goose.wp.fvAnnot false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem authority.wp_proof (wp_SplitN : _root_.Perennial.strings.SplitN.spec (GF := GF) (hG := hG)) :
    authority.spec (GF := GF) (hG := hG) := by
  intro ep
  wp_start as %Hplain
  obtain ⟨Hsep, Hu, Hus, Hbound⟩ := Hplain
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  wp_auto
  have h1 : strings.splitN ep go!"://" (sint.Z (W64 2)) = [ep] := by
    have hs : strings.split ep go!"://" = [ep] := strings.split_not_found ep _ fun j hj =>
      Hsep (hj.isInfix.trans (List.drop_suffix j ep).isInfix)
    rw [show sint.Z (W64 2) = ((2 : Nat) : Int) from rfl,
      strings.splitN_pos ep go!"://" (by decide) 2 (by omega), hs, if_pos (by simp)]
  wp_apply (wp_SplitN ep go!"://" (W64 2) (fun _ _ => Hbound)) $$ [$Hstr] as %sl ⟨Hsl, -, -⟩
  rw [h1]
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  have hx : ([ep] : List GoString).length = 1 := rfl
  rw [decide_eq_true (show sint.Z sl.len < sint.Z (W64 2) by word)]
  wp_auto
  wp_apply strings.wp_HasPrefix ep go!"unix:" $$ [$Hstr]
  rw [decide_eq_false Hu]
  wp_auto
  wp_apply strings.wp_HasPrefix ep go!"unixs:" $$ [$Hstr]
  rw [decide_eq_false Hus]
  wp_auto
  iapply HΦ
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial

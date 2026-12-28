/-
The proof of `timeoutConn.Read`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn__Read

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [π : NetProtoGS]

theorem transport.timeoutConn.Read.wp_proof :
    transport.timeoutConn.Read.spec (GF := GF) (hG := hG) := by
  intro cii wt rt S Rd k st R p xs hrt
  wp_start as ⟨#HR, %hpos, HS, HP, Hp⟩
  iunfold connReadOk at HR
  have hn : ¬ sint.Z (W64 0) < sint.Z rt := by
    have : sint.Z (W64 0) = 0 := rfl
    omega
  wp_auto
  simp only [hn, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  wp_bind (App (Val #(methods cii.ty go!"Read" cii.v)) (Val #p))
  iapply HR $$ %k %st %R %p %xs [HS HP Hp]
  · iframe HS HP Hp
    ipureintro; exact hpos
  iintro !> %n %err H
  wp_auto
  iapply HΦ $$ H

end proof

end EtcdGrove
end Perennial

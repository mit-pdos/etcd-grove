/-
The proof of `encTRes` (`Spec/.../dist/kvremote/encTRes.lean`): the fields' appends, in order (the key-values through `encKVs`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encTRes
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Int
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__I64
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Bool
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encKVs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [enc_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Assumptions]

theorem encTRes.wp_proof (wp_Int : Enc.Int.spec (GF := GF) (hG := hG)) (wp_I64 : Enc.I64.spec (GF := GF) (hG := hG)) (wp_Bool : Enc.Bool.spec (GF := GF) (hG := hG)) (wp_encKVs : encKVs.spec (GF := GF) (hG := hG)) :
    encTRes.spec (GF := GF) (hG := hG) := by
  intro e bs x m
  wp_start as ⟨He, #Hr⟩
  ihave #Penc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc $$ []
  · iPkgInit
  iunfold EtcdGrove.etcd_txnlin.tresOwn at Hr
  icases Hr with ⟨%Hf, #Hk⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := Hf
  try wp_auto
  wp_apply wp_Int _ _ x.Kind' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_I64 _ _ x.N' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_Bool _ _ x.Ok' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_encKVs _ _ x.KVs' m.kvs DFrac.discard $$ [He] as ⟨He, -⟩
  · iframe; iexact Hk
  try wp_auto
  wp_apply wp_I64 _ _ x.Count' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_Bool _ _ x.More' $$ [He] as He
  · iframe
  try wp_auto
  iapply HΦ
  rw [h1, h2, h3, h4, h5]
  simp only [tResBytes, ← List.append_assoc]
  iexact He

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial

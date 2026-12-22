/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/endpoints/internal/jdecMember_Update.lean` (jsongen's generated code),
over `models.lab/jsoncodec`'s `At`, `String` and `Uint`: the three exact field names, in the generated order.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.internal.jdecMember_Update
public import Net.Spec.models_lab.jsoncodec.At
public import Net.Proof.models_lab.jsoncodec.DecPlain
public import Net.Proof.models_lab.jsoncodec.DecQuote

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.internal.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.client.v3.naming.endpoints in
theorem internal.jdecMember_Update.wp_proof
    (wp_At : models_lab.jsoncodec.At.spec (GF := GF) (hG := hG))
    (wp_String : models_lab.jsoncodec.String.spec (GF := GF) (hG := hG))
    (wp_Uint : models_lab.jsoncodec.Uint.spec (GF := GF) (hG := hG)) :
    internal.jdecMember_Update.spec (GF := GF) (hG := hG) := by
  intro b dq bs i p e u m c rest hmd hok hb hc
  have hcE : JsonScan.numEnd c := by
    rcases hc with rfl | rfl
    · exact JsonScan.numEnd_comma
    · exact JsonScan.numEnd_rb
  wp_start as ⟨Hb, Hp⟩
  cases m with
  | metadata =>
    have h0 : bs[uint.nat i]? = some (W8 110) := by
      have := congrArg (fun l => l[0]?) hb
      simp only [List.getElem?_drop] at this
      simpa [internal.UpdMember.val, membership.JVal.json] using this
    have hi : uint.nat i < bs.length := (List.getElem?_eq_some_iff.mp h0).1
    have hsk := skipEnd_ns' bs _ _ h0 (by decide)
    ihave %Hlen := ownSlice_len $$ Hb
    have hl63 := len_lt b bs Hlen
    simp only [internal.UpdMember.key]
    wp_auto
    wp_apply (wp_At b dq bs i (W8 110) (by omega) (by rw [hsk]; exact h0)) $$ Hb as Hb
    rw [hsk]
    try wp_auto
    rw [hmd]
    try wp_auto
    rw [show W64 ((uint.nat i : Nat) : Int) + W64 4 =
        W64 ((uint.nat i + internal.UpdMember.metadata.val.json.length : Nat) : Int) by
      simp only [internal.UpdMember.val, membership.JVal.json, List.length_cons, List.length_nil]; word]
    iapply HΦ
    iframe
  | addr s =>
    rw [internal.addr_json] at hb ⊢
    simp only [internal.UpdMember.key]
    wp_auto
    wp_apply (models_lab.jsoncodec.String.spec_quote wp_String b dq bs i s (c :: rest) hok hb) $$ Hb as Hb
    try wp_auto
    iapply HΦ
    iframe
  | op x =>
    have hx : uint.nat x < 256 := x.isLt
    simp only [internal.UpdMember.key]
    wp_auto
    wp_apply (models_lab.jsoncodec.Uint.spec_plain wp_Uint b dq bs i (W64 255) (uint.nat x) c rest hcE hb
      (by rw [show uint.nat (W64 255) = 255 from rfl]; omega) (by decide)) $$ Hb as Hb
    try wp_auto
    rw [show W8 (uint.Z (W64 ((uint.nat x : Nat) : Int))) = x by word,
      show (JsonScan.decN (uint.nat x)).length = (internal.UpdMember.op x).val.json.length from rfl]
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial

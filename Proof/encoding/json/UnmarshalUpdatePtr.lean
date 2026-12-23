/-
`json.Unmarshal` into a `*internal.Update` (`Spec/encoding/json/UnmarshalUpdatePtr.lean`; #102 item 7): the
encoding/json model's `Unmarshal` (its first route) dispatches a `*Update` to its generated
`JSONModelUnmarshal` (`unmarshalVia`: the pointer type has that method), under the contract
`internal.updateJ`; the scanner's contract `scanOk JsonScan.scanF` is a hypothesis (linked:
`jsoncodec.scanOk_scanF`), as in `UnmarshalHashKVRequestPtr.lean`.
-/
module

public import Spec.encoding.json.UnmarshalUpdatePtr
public import Spec.encoding.json.Codec.Unmarshal
public import Net.Proof.models_lab.jsoncodec.ScanOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKV
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.internal.Update__JSONModelUnmarshal

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [json_sem : encoding.json.Assumptions]
variable [nam_sem : go_etcd_io.etcd.client.v3.naming.endpoints.internal.Assumptions]

open go_etcd_io.etcd.client.v3.naming.endpoints in
/-- The codec contract of one `json.Unmarshal(data, p)` of `updateJson op addr` into the `Update` `u`. -/
def internal.updateJ (p : Loc) (u : internal.Update) (op : w8) (addr : GoString) :
    models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ _ => iprop(False)
    dec := fun bs _ Ψ => iprop(⌜bs = internal.updateJson op addr⌝ ∗ p ↦ u ∗
      (p ↦ (⟨op, addr, GoInterface.nil⟩ : internal.Update) -∗ Ψ true)) }

theorem internal.jsonValid_updateJson (op : w8) (addr : GoString)
    (hl : (internal.updateJson op addr).length < 2 ^ 63) :
    models_lab.jsoncodec.jsonValid JsonScan.scanF (internal.updateJson op addr) := by
  refine (etcdserverpb.validL_iff_jsonValid _ hl).mp ?_
  unfold models_lab.jsoncodec.validL
  simp [JsonScan.scanF, internal.scanL_updateJson, JsonScan.skipEnd]

open go_etcd_io.etcd.client.v3.naming.endpoints in
theorem encoding.json.UnmarshalUpdatePtr.wp_proof
    (wp_Unmarshal : _root_.Perennial.encoding.json.Unmarshal.spec (GF := GF) (hG := hG))
    (wp_method : internal.Update.JSONModelUnmarshal.spec (GF := GF) (hG := hG))
    (hscan : ⊢ models_lab.jsoncodec.scanOk (GF := GF) JsonScan.scanF models_lab.jsoncodec.scanFn) :
    encoding.json.UnmarshalUpdatePtr.spec (GF := GF) (hG := hG) := by
  intro sl dq op addr p u haddr hmd
  wp_start_folded as ⟨Hsl, Hp⟩
  have h1 : go.typeSetContains (go.GoType.PointerType internal.Update.ty)
      _root_.Perennial.encoding.json.modelUnmarshaler.ty = true := by go_type_set
  ihave %Hlen := ownSlice_len $$ Hsl
  have hl63 : (internal.updateJson op addr).length < 2 ^ 63 := by
    have := Hlen.1; have := Hlen.2
    have : sint.nat sl.len < 2 ^ 63 := by word
    omega
  have hvalid := internal.jsonValid_updateJson op addr hl63
  wp_apply (wp_Unmarshal.1 (internal.updateJ p u op addr) JsonScan.scanF sl dq (internal.updateJson op addr)
    (interface.mkOk (go.GoType.PointerType internal.Update.ty) #p)
    (fun ok => iprop(⌜ok = true⌝ ∗ p ↦ (⟨op, addr, GoInterface.nil⟩ : internal.Update)))) $$ [Hsl Hp]
    as %err ⟨Hsl, Hret⟩
  · iframe
    isplitr [Hp]
    · simp only [_root_.Perennial.encoding.json.unmarshalVia, interface.mkOk, h1, ↓reduceIte]
      isplitr
      · iapply hscan
      unfold _root_.Perennial.encoding.json.unmarshalAt
      iintro %data %dq' %bs' %Ψ %Φ' Hd Hdec Hk
      unfold internal.updateJ; dsimp only
      icases Hdec with ⟨%Hbs, Hp, Hpost⟩
      subst Hbs
      wp_apply (wp_method p data dq' op addr p u haddr hmd) $$ [$Hd $Hp] as ⟨Hd, Hp⟩
      iapply Hk $$ Hd
      ileft
      isplitr
      · ipureintro; exact hvalid
      iexists true
      isplitr
      · ipureintro; exact ⟨fun _ => rfl, fun _ => rfl⟩
      iapply Hpost $$ Hp
    · unfold internal.updateJ; dsimp only
      iframe
      isplitr
      · ipureintro; rfl
      iintro Hp
      iframe
      ipureintro; rfl
  unfold _root_.Perennial.encoding.json.unmarshalRet
  icases Hret with (⟨%Hv, %ok, %Hok, %Ht, Hp⟩ | ⟨%Hbad, -⟩)
  · have herr : err = GoInterface.nil := Hok.2 Ht
    subst herr
    iapply HΦ
    iframe
  · exact absurd hvalid Hbad.1

end proof

end EtcdGrove
end Perennial

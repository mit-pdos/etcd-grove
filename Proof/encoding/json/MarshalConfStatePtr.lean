/-
`json.Marshal` of a `*raftpb.ConfState` (`Spec/encoding/json/MarshalConfStatePtr.lean`; ax-codec item
3, 2026-12-03): the encoding/json model's `Marshal` dispatches a `*ConfState` to its
`JSONModelMarshalPtr` (`marshalVia`: `*ConfState` has that method), whose proof bounds the bytes by
`21 n + 94` for `n` ids, within `25 n + 128`.
-/
module

public import Spec.encoding.json.MarshalConfStatePtr
public import Spec.encoding.json.Codec.Marshal

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [json_sem : encoding.json.Assumptions]
variable [pb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

/-- The bound on a conf state's JSON: at most `25 n + 128` bytes for at most `n` ids. -/
def raftpb.csJsonOk (n : Nat) : Option (List w8) → Prop
  | some bs => bs.length ≤ 25 * n + 128
  | none => False

/-- The codec contract of one `json.Marshal(cs)` call: `csOkN n cs`, and bytes within the bound. -/
def raftpb.confStatePtrEncJ (cs : Loc) (n : Nat) : models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ Ψ => iprop(storage.csOkN n cs ∗
      (∀ bs : List w8, ⌜bs.length ≤ 25 * n + 128⌝ -∗ Ψ (some bs)))
    dec := fun _ _ _ => iprop(False) }

theorem encoding.json.MarshalConfStatePtr.wp_proof
    (wp_Marshal : _root_.Perennial.encoding.json.Marshal.spec (GF := GF) (hG := hG))
    (wp_method : raftpb.ConfState.JSONModelMarshalPtr.spec (GF := GF) (hG := hG)) :
    encoding.json.MarshalConfStatePtr.spec (GF := GF) (hG := hG) := by
  intro cs n
  wp_start_folded as Hcs
  have h1 : go.typeSetContains (go.GoType.PointerType go_etcd_io.raft.v3.raftpb.ConfState.ty)
      _root_.Perennial.encoding.json.modelMarshalerPtr.ty = true := by go_type_set
  wp_apply (wp_Marshal (raftpb.confStatePtrEncJ cs n) (fun _ _ => (W64 0, W64 0)) _
    (fun r => iprop(⌜raftpb.csJsonOk n r⌝))) $$ [Hcs] as %s %err Hret
  · iframe
    isplitr
    · simp only [_root_.Perennial.encoding.json.marshalVia, h1, ↓reduceIte,
        _root_.Perennial.encoding.json.marshalAt]
      unfold raftpb.confStatePtrEncJ; dsimp only
      iintro %Ψ' %Φ' ⟨Hcs, Hk⟩ Hpost
      iunfold storage.csOkN at Hcs
      icases Hcs with (%Hnull | ⟨%c, Hc, %Hcnt⟩)
      · wp_apply (wp_method cs cs ⟨[], [], [], [], false⟩) $$ [] as %s' ⟨%bs, Hs, Hcap, %Hbs⟩
        · ileft; ipureintro; exact Hnull
        icases Hpost with ⟨Hok, -⟩
        iapply Hok $$ Hs Hcap
        iapply Hk
        ipureintro
        simp only [raftpb.csIds, List.length_nil] at Hbs
        omega
      · wp_apply (wp_method cs cs c) $$ [Hc] as %s' ⟨%bs, Hs, Hcap, %Hbs⟩
        · iright; iframe
        icases Hpost with ⟨Hok, -⟩
        iapply Hok $$ Hs Hcap
        iapply Hk
        ipureintro
        have : raftpb.csIds c = storage.csIdCount c := rfl
        omega
    · unfold raftpb.confStatePtrEncJ; dsimp only
      iframe
      iintro %bs %Hbs
      ipureintro
      exact Hbs
  unfold _root_.Perennial.encoding.json.marshalRet
  icases Hret with (⟨%Herr, %bs, Hs, -, %Hbs⟩ | ⟨%Herr, %Hbs⟩)
  · subst Herr
    iapply HΦ
    iexists bs
    iframe
    ipureintro
    exact Hbs
  · exact absurd Hbs id

end proof

end EtcdGrove
end Perennial

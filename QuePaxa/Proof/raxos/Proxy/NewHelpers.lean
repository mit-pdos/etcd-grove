/-
Package `proxy`: helpers for `NewProxy`'s proof (`NewProxy.lean`): new bag channels, the
configuration's strings, `Init` (mode 0) and `RegisterRPC`.
-/
module

public import QuePaxa.Proof.raxos.Proxy.Store
public import QuePaxa.Proof.raxos.Proxy.Defs
public import QuePaxa.Proof.raxos.Hyp
public import Perennial.Proof.time.Link
public import Perennial.Proof.time.Results
public import QuePaxa.Proof.raxos.Hyp

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos


open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.raxos.pure Perennial.raxos.msg
open raxos.replica.src

/-! ## The configuration's strings -/

theorem np_decStr_small (k : Nat) (hk1 : 1 ≤ k) (hk5 : k ≤ 255) :
    hyp.strconv.smallDigits (decStr k) ∧ hyp.strconv.decVal (decStr k) = k :=
  let h := decimal_atoi k (by omega); ⟨h.2.1, h.2.2⟩

/-- Client `c`'s name, as `NewProxy`'s `strconv.Atoi` reads it. -/
theorem np_decStr_client (c : Nat) (hc : c < nC) :
    hyp.strconv.smallDigits (decStr (21 + c)) ∧ hyp.strconv.decVal (decStr (21 + c)) = 21 + c :=
  let h := decimal_atoi (21 + c) (by have := nC_lt; omega); ⟨h.2.1, h.2.2⟩

theorem w64_21_inj (a b : Nat) (ha : a < nC) (hb : b < nC) :
    W64 (21 + (a : Int)) = W64 (21 + (b : Int)) ↔ a = b := by
  have := nC_lt
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp [W64] at this
    omega
  · rintro rfl; rfl

theorem np_strOk_nil : strOk go!"nil" := by unfold strOk; decide

theorem np_nilBatch_ok' : batchOk nilBatch := by
  refine ⟨?_, np_strOk_nil, ?_⟩
  · unfold i64Ok nilBatch; simp only; omega
  · intro m hm; simp [nilBatch] at hm

theorem np_nilBatch_ok : batchFit nilBatch := ⟨np_nilBatch_ok', by decide +kernel⟩

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]

set_option goose.wp.extras true

/-- A new bag channel of capacity `n`. -/
theorem wp_make_bag_n {V : Type} [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V]
    {t : go.GoType} [IntoValTyped (GF := GF) V t] (P : V → IProp GF) (n : w64)
    (hn : 0 ≤ sint.Z n ∧ sint.Z n < 2 ^ 32) :
    {{ (True : IProp GF) }}
      (App (Val #(functions go.make2 [go.GoType.ChannelType go.ChanDir.sendrecv t]))
        (Val #n))
    {{ (ch : Loc), RET #ch; ∃ γc, isChanBag γc ch P }} := by
  iintro %Φ - HΦ
  iapply wp_fupd
  wp_apply (chan.wp_make2 (V := V) n) as %ch %γc ⟨#Hch, -, Hoc⟩
  · ipureintro; exact hn
  have Hs : match (if n = W64 0 then ChanState.Idle else ChanState.Buffered ([] : List V)) with
      | .Idle | .Buffered [] => True | _ => False := by
    by_cases h : n = W64 0
    · rw [if_pos h]; trivial
    · rw [if_neg h]; trivial
  imod start_bag P _ ch γc Hs $$ Hch Hoc with #Hbag
  imodintro
  iapply HΦ
  iexists γc; iexact Hbag

/-- The genesis batch `{Sender: -1, Messages: nil, Id: "nil"}`'s value. -/
theorem np_repCB_nil (v : raxos.proto.client.ClientBatch) (h1 : v.Sender' = W64 (-1))
    (h2 : v.Messages' = slice.nil) (h3 : v.Id' = go!"nil") (h4 : v.unknownFields'.len = W64 0) :
    ⊢ repCBVal (GF := GF) v .discard nilBatch := by
  unfold repCBVal
  iexists []
  isplitr
  · ipureintro; rw [h1, h3]; exact ⟨rfl, rfl, h4⟩
  rw [h2]
  isplitl
  · iapply ownSlice_nil
  unfold repList
  isplitl
  · ipureintro; rfl
  iapply BigSepL.bigSepL_nil.2; iempintro

variable [raxos.replica.src.Assumptions]

/-- `Init(0, name, 8, 8)`: the resident store, empty. -/
theorem Init.wp_proof0 (name : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src }}
      (App (App (App (App (Val (@! raxos.replica.src.Init)) (Val #(W64 0))) (Val #name))
        (Val #(W64 8))) (Val #(W64 8)))
    {{ (bm : Loc), RET #bm; ∃ kvm : Loc, bm.[Benchmark, go!"mode"] ↦□ W64 0 ∗
        bm.[Benchmark, go!"keyLen"] ↦□ W64 8 ∗ bm.[Benchmark, go!"KVStore"] ↦□ kvm ∗
        kvm ↦$ (∅ : GMap GoString GoString) }} := by
  wp_start
  iapply wp_fupd
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := GoString)) as %kvm Hkvm
  iStructNamed b
  ipersist mode
  ipersist keyLen
  ipersist KVStore
  imodintro
  iapply HΦ
  iexists kvm
  iframe Hkvm
  iframe #

/-- `pr.RegisterRPC(obj, code)`: a new pair in the table. -/
theorem Proxy.RegisterRPC.wp_proof (pr rt : Loc) (RT : GMap w8 Loc) (obj : GoInterface) (code : w8) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
        pr.[Proxy, go!"rpcTable"] ↦□ rt ∗ rt ↦$ RT }}
      (App (App (Val (pr @!! go.GoType.PointerType Proxy.ty @!! go!"RegisterRPC")) (Val #obj))
        (Val #code))
    {{ (rp : Loc), RET #(); rt ↦$ (<[code := rp]> RT) ∗
        rp ↦ raxos.common.RPCPair.mk code obj }} := by
  wp_start as ⟨#Hrt, Hm⟩
  wp_auto
  wp_apply wp_mapInsert $$ Hm as Hm
  iapply HΦ
  iframe

end proofs

end Perennial.raxos

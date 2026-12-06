/-
# kvremote's far-side store (`notes/etcd-dist-plan.md` §11.3; kv scw, #84, 2026-12-06)

The cluster's one KV state as `remote`'s store (`RBase`, `Net/Proof/.../lib/remote/Defs.lean`),
over txnwork's model and its family `txnFam` (owned values: an `Input`'s and an `Output`'s model
records through `inOwn`/`outOwn`):

- **The input predicate** `G`: which inputs the store serves (the kv workload's: every input).
- **The wire input** `VIn G`: a model input `Gen` may return (`GenIn`) satisfying `G`; a Go value
  describes it when it boxes an `Input` holding it (`inOwn`). Its bytes are `inputBytes` (cut to
  nothing past a slice's length, which no input `EncInput` encodes reaches: `inEnc`).
- **The output** `VOut` (`StoreAns.lean`): not the unknown one, its bytes fitting a slice; a Go
  value describes it when it boxes an `Output` holding it (`outOwn`). Its bytes are `outputBytes`.
- **The base store** `kvB` and **the answers** `kvAns` (`StoreAns.lean`): the state steps by
  `mrun`, and the far side may answer any output `outEqualL` accepts against the model's
  (`TStep.ok`'s premise), chosen after `lin`'s commit (`ansFor`).
- **The state** `sys st ∗ ⌜kvGood st⌝`, for a predicate `sys` of the store's states (the
  cluster's KV state, abstracted, at the deployment), and the mask `Eop` of its invariants.
- The unknown output: `Output{Err: true}` (`errOut`), its bytes `errM`'s; the dialer's decoding of
  them is a boxed `Output` holding `errM` (`unkRcv`: `DecOutput` allocates its slices).

`kvPendDec`: `txnFam`'s model `tSeq` steps an answered operation as `TStep.ok` (`kvAns` is its
premise), an unknown one as `TStep.errW`/`errR` (`isWriteK` is `isWriteL` on `Gen`'s inputs,
`isWriteK_gen`), and its decodings are the operations' Go values (`txnDOk`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.StoreAns
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.BytesInj
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnFam
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Pend

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open EtcdGrove EtcdGrove.etcd_txnlin
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open Classical

section pure
variable [GooseExts]

/-- **A wire input** (see the file header). -/
abbrev VIn (G : InM → Prop) := {x : InM // GenIn x ∧ G x}

instance VIn.countable (G : InM → Prop) : Pos.Countable (VIn G) :=
  .ofInjective (fun x => Pos.Countable.encode x.1) (fun _ _ h => Subtype.ext (Pos.encode_inj h))

instance VOut.countable : Pos.Countable VOut :=
  .ofInjective (fun y => Pos.Countable.encode y.1) (fun _ _ h => Subtype.ext (Pos.encode_inj h))

/-- An input's bytes, cut to nothing past a slice's length. -/
def inEnc (x : InM) : List w8 := if (inputBytes x).length < 2 ^ 63 then inputBytes x else []

theorem inEnc_len (x : InM) : (inEnc x).length < 2 ^ 63 := by
  unfold inEnc; split
  · assumption
  · simp

theorem inEnc_eq (x : InM) (h : (inputBytes x).length < 2 ^ 63) : inEnc x = inputBytes x := by
  unfold inEnc; rw [if_pos h]

/-- The unknown output's model. -/
def errM : OutM := { zOut with err := true }

theorem errM_len : (outputBytes errM).length < 2 ^ 63 := by
  simp [errM, zOut, outputBytes, kvsBytes, encU64_length, encBool]

/-- An answer of the store as one of the model's. -/
def ansM : linkv.Ans VOut → linkv.Ans OutM
  | .ok o => .ok o.1
  | .err => .err

/-- **The decoding** of an operation on `i` answered `a`. -/
def kvDec {G : InM → Prop} (i : VIn G) (a : linkv.Ans VOut) : InM × linkv.Ans OutM := (i.1, ansM a)

/-- `tpost` is closed under late effects. -/
theorem tpost_closed (S : linkv.PSet GSt InM) (i : InM) (o : linkv.Ans OutM) :
    linkv.PSet.Closed TS (tpost S i o) := by
  intro c c' ⟨c₀, c₁, c₂, h0, h1, h2, h3⟩ hr
  exact ⟨c₀, c₁, c₂, h0, h1, h2, h3.trans hr⟩

/-- `tSeq` steps a state with a configuration `c` by one `TStep` from `c`. -/
theorem tSeq_of_step {S : linkv.PSet GSt InM} {c c' : linkv.PCfg GSt InM} {i : InM}
    {o : linkv.Ans OutM} (hc : S c) (h : TStep c i o c') :
    ∃ S', tSeq.step S (i, o) = some S' ∧ S' c' ∧ linkv.PSet.Closed kvB S' := by
  have hp : tpost S i o c' := ⟨c, c, c', hc, .refl _, h, .refl _⟩
  refine ⟨tpost S i o, ?_, hp, closed_kvB (tpost_closed S i o)⟩
  show (if ∃ c, tpost S i o c then some (tpost S i o) else none) = _
  rw [if_pos ⟨_, hp⟩]

end pure

section store
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **The unknown output** (`Output{Err: true}`). -/
def errOut : Output := { (zero_val Output) with Err' := true }

/-- The unknown output holds `errM`. -/
theorem outOwn_errOut : ⊢ outOwn (GF := GF) errOut errM := by
  have h1 : errOut.Res' = slice.nil := rfl
  have h2 : errOut.KVs' = slice.nil := rfl
  have h3 : errM.kvs = [] := rfl
  have h4 : errM.res = [] := rfl
  unfold outOwn
  rw [h1, h2, h3, h4]
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  isplitr
  · iexists []
    isplitr
    · iapply (ownSlice_nil (V := TRes) DFrac.discard)
    · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
  · iapply (ownSlice_nil (V := KV) DFrac.discard)

/-- **The cluster's KV as `remote`'s store** (see the file header). -/
def kvR (G : InM → Prop) (sys : GSt → IProp GF) (Eop : CoPset) : RBase GF GSt InM (VIn G) VOut where
  ivAt x i := iprop(∃ y : Input, ⌜x = boxIn y⌝ ∗ inOwn y i.1)
  ovAt v o := iprop(∃ y : Output, ⌜v = boxOut y⌝ ∗ outOwn y o.1)
  ivAt_persistent _ _ := by infer_instance
  ovAt_persistent _ _ := by infer_instance
  encIn i := inEnc i.1
  encOut o := outputBytes o.1
  encIn_len i := inEnc_len i.1
  encOut_len o := o.2.2
  B := kvB
  mi := Subtype.val
  sysState st := iprop(sys st ∗ ⌜kvGood st⌝)
  good := kvGood
  sysState_good st := by iintro ⟨-, %h⟩; ipureintro; exact h
  Eop := Eop
  unk _ := boxOut errOut
  encUnk _ := outputBytes errM
  encUnk_len _ := errM_len
  reads_stay := kvB_reads_stay
  ansOk := kvAns
  unkRcv _ x := iprop(∃ y : Output, ⌜x = boxOut y⌝ ∗ outOwn y errM)
  unkRcv_persistent _ _ := by infer_instance
  unkRcv_unk _ := by
    iexists errOut
    isplitr
    · ipureintro; rfl
    · iapply outOwn_errOut

instance kvR_timeless (G : InM → Prop) (sys : GSt → IProp GF) (Eop : CoPset)
    [h : ∀ st, Timeless (sys st)] (st : GSt) : Timeless ((kvR G sys Eop).sysState st) := by
  simp only [kvR]; infer_instance

/-- **`remote.Run.spec`'s `hinj`**: an output is told by its bytes (`outputBytes_inj`). -/
theorem kvR_hinj (G : InM → Prop) (sys : GSt → IProp GF) (Eop : CoPset) (o o' : VOut)
    (h : (kvR G sys Eop).encOut o = (kvR G sys Eop).encOut o') : o = o' :=
  Subtype.ext (outputBytes_inj h o.2.2)

include sem package_sem in
/-- **porcupine's model is the store's, at good configurations** (`remote.PendDec`, over
`txnFam`). -/
theorem kvPendDec (G : InM → Prop) (sys : GSt → IProp GF) (Eop : CoPset) :
    PendDec (kvR G sys Eop) (txnFam (GF := GF)) kvDec where
  init := rfl
  ok s c i o hc _ ha := by
    obtain ⟨S', h1, h2, h3⟩ := tSeq_of_step hc (TStep.ok c i.1 o.1 ha)
    exact ⟨S', h1, h2, h3⟩
  errW s c i hc _ hw := by
    have hw' : isWriteL i.1 = true := by
      rw [← isWriteK_gen i.1 i.2.1]; exact hw
    exact tSeq_of_step hc (TStep.errW c i.1 hw')
  errR s c i hc _ hw := by
    have hw' : isWriteL i.1 = false := by
      rw [← isWriteK_gen i.1 i.2.1]; exact hw
    exact tSeq_of_step hc (TStep.errR c i.1 hw')
  dOk_ok x v i o := by
    simp only [kvR, txnFam, txnDOk, kvDec, ansM]
    iintro ⟨⟨%y, %hx, #Hy⟩, ⟨%z, %hv, #Hz⟩⟩
    iexists y, z, o.1
    isplitr
    · ipureintro
      refine ⟨hx, hv, ?_, i.2.1.1.2.2.2.2.2.1⟩
      unfold ansOf; rw [o.2.1]; rfl
    isplitl []
    · iexact Hy
    · iexact Hz
  dOk_err x v i := by
    simp only [kvR, txnFam, txnDOk, kvDec, ansM]
    iintro ⟨⟨%y, %hx, #Hy⟩, ⟨%z, %hv, #Hz⟩⟩
    iexists y, z, errM
    isplitr
    · ipureintro
      exact ⟨hx, hv, rfl, i.2.1.1.2.2.2.2.2.1⟩
    isplitl []
    · iexact Hy
    · iexact Hz
  noObs _ := rfl

end store

/-! ## The store at the global ghost state -/

section global
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}

/-- **Every input** (the kv workload's input predicate). -/
abbrev kvAll : InM → Prop := fun _ => True

/-- **`kvR` as the global ghost state sees it** (a machine's boot share): its values are a machine's
(`ivAt`/`ovAt` read its heap), so here they are `True`; the rest is `kvR`'s. A service's protocols
(`remoteAddr`) and the pending invariant (`pendCtx`) never read the values, so at a machine they are
`kvR`'s (`remoteAddr_kvRG`, `pendCtx_kvRG`, by `rfl`). -/
def kvRG (G : InM → Prop) (sys : GSt → IProp GF) (Eop : CoPset) : RBase GF GSt InM (VIn G) VOut where
  ivAt _ _ := iprop(True)
  ovAt _ _ := iprop(True)
  ivAt_persistent _ _ := by infer_instance
  ovAt_persistent _ _ := by infer_instance
  encIn i := inEnc i.1
  encOut o := outputBytes o.1
  encIn_len i := inEnc_len i.1
  encOut_len o := o.2.2
  B := kvB
  mi := Subtype.val
  sysState st := iprop(sys st ∗ ⌜kvGood st⌝)
  good := kvGood
  sysState_good st := by iintro ⟨-, %h⟩; ipureintro; exact h
  Eop := Eop
  unk _ := boxOut errOut
  encUnk _ := outputBytes errM
  encUnk_len _ := errM_len
  reads_stay := kvB_reads_stay
  ansOk := kvAns

/-- `txnFam`'s model at the global ghost state (no values: `txnModelG`'s `rep` is `False`). -/
def txnModelG : github_com.anishathalye.porcupine.ModelSpec GF (linkv.PSet GSt InM) where
  M := tM (decL [])
  rep _ _ _ := iprop(False)
  ioOk _ _ := iprop(True)
  ioOk_pers _ _ := by infer_instance

/-- **`txnFam` as the global ghost state sees it**: its decodings and model (`txnFam`'s), no
decoding facts (`dOk` is `False`). The pending library reads only the decodings and the model, so
at a machine `pendCtx`/`pendLib` at `txnFamG` are at `txnFam` (`pendCtx_kvRG`, `pendLib_txnFamG`). -/
def txnFamG : lintest.LinFam GF (linkv.PSet GSt InM) where
  D := InM × linkv.Ans OutM
  D_countable := inferInstance
  M := tSeq
  dOk _ _ _ := iprop(False)
  dOk_pers _ _ _ := by infer_instance
  T := Unit
  S _ := txnModelG
  init _ := rfl
  tab ds := by
    match ds with
    | [] =>
      iintro -
      iexists ()
      isplitr
      · ipureintro; intro e he; cases he
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
    | _ :: _ =>
      iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨H, -⟩
      iexfalso
      iexact H

end global

section machine
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]
variable [π : Net.NetProtoGS] [ρ : RemoteGS]

theorem remoteAddr_kvRG (G : InM → Prop) (sys : GSt → IProp GF) (Eop : CoPset) (a : GoString) :
    remoteAddr (Gg := hG.goose_globalGS) (kvRG G sys Eop) a ⊢
      remoteAddr (Gg := hG.goose_globalGS) (kvR G sys Eop) a := .rfl

theorem pendCtx_kvRG (G : InM → Prop) (sys : GSt → IProp GF) (Eop : CoPset) (γ : PendNames) :
    pendCtx (Gg := hG.goose_globalGS) (kvRG G sys Eop) (txnFamG (GF := GF)) γ ⊢
      pendCtx (Gg := hG.goose_globalGS) (kvR G sys Eop) (txnFam (GF := GF)) γ := .rfl

theorem pendLib_txnFamG (γ : PendNames) :
    pendLib (Gg := hG.goose_globalGS) (St := GSt) (J := InM) (txnFamG (GF := GF)) γ
        (txnFamG (GF := GF)).M.init ⊢
      pendLib (Gg := hG.goose_globalGS) (txnFam (GF := GF)) γ (txnFam (GF := GF)).M.init := .rfl

end machine

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial

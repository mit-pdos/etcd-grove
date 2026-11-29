/-
Lean-first (no Rocq counterpart).

# The store's wire (k8s-dist K10-10; `notes/k8s-dist-k10.md`, "K10-9" and "K10-10")

`StoreCodec()` (`examples/k8s/dist/storecodec.go`) is an asymmetric wire: the API server's `EncOut` encodes a
`k8s.Output` (`EncStoreOut`, the `Compacted` flag computed by `compacted` of its `Raw`), the client's `DecOut` returns
a `StoreOut`. Its service `storeSvc upd` (a `remote.DoSvc Input SOut`, over the slot update `upd`):

- an input `i` is the Go value `mkOk Input #i` (`ivAt`), its bytes `inBytes i` (`EncInput`'s);
- an output is a model answer `o : SOut` (the plain fields of `Output`, not its `Raw`, and the flag): on the far
  side a `k8s.Output` `y` with those plain fields whose `compacted(y.Raw)` is `o.Compacted` (`ovAt`), on the
  dialer's side a decoded `StoreOut` (`ovRcv`); its bytes `o.bytes` (`encOutput`'s);
- the far side answers nothing but outputs (`unkAns := False`: `k8s.Serve` always answers an `Output`);
  `Unknown(in)` is a failed watch's or a failed call's output (`unkOut`), `IsUnknown` of an output reads `Err` and
  `WFailed` (`isUnk`).

The bytes are total (`cap63`): a value describes only a model value whose bytes fit in a slice, so the codec's
proofs read `cap63 bs = bs` off the slice they return (`ownSlice_len`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.KModel
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.DoSvc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open k8s k8s_etcd3
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj)

section bytes
variable [GooseExts] [GoGlobalContext]

def objBytes (o : Obj) : List w8 :=
  encStr o.Namespace' ++ encStr o.Name' ++ encStr o.UID' ++ encStr o.Value' ++ encStr o.Node' ++
    encStr o.App' ++ encU64 o.ResourceVersion' ++ encBool o.Annotated'

def inBytes (x : Input) : List w8 :=
  encU64 x.Kind' ++ encStr x.Key' ++ encStr x.Val' ++ encStr x.Node' ++ encStr x.App' ++
    encBool x.HasReject' ++ encStr x.Reject' ++ encBool x.NoOp' ++ encBool x.IgnoreNotFound' ++
    encStr x.UID' ++ encBool x.HasPreUID' ++ encStr x.PreUID' ++ encBool x.HasPreRV' ++ encStr x.PreRV' ++
    encBool x.UseCached' ++ objBytes x.Cached' ++ encStr x.MinRV' ++ encStr x.ListKey' ++
    encBool x.Recursive' ++ encU64 x.Match' ++ encU64 x.Field' ++ encStr x.SelNS' ++ encStr x.SelName' ++
    encStr x.SelNode' ++ encStr x.SelApp' ++ encU64 x.Limit' ++ encU64 x.Client' ++ encStr x.WKey' ++
    encU64 x.SendInit' ++ encBool x.Bookmarks' ++ encU64 x.Behavior' ++ encBool x.Skip'

/-- **An API server's answer, as the model sees it** (K10-9's `SOut`): the plain fields of `k8s.Output` (not its
`Raw`, which the wire does not carry: D2) and whether the store answered etcd's "compacted". -/
structure SOut where
  Err : w64
  ErrKey : GoString
  ErrRV : w64
  ErrMsg : GoString
  Namespace : GoString
  Name : GoString
  UID : GoString
  Value : GoString
  Node : GoString
  App : GoString
  RV : w64
  Items : GoString
  ListRV : w64
  Continue : GoString
  HasRemaining : Bool
  Remaining : w64
  WEvents : GoString
  WFailed : Bool
  Compacted : Bool

def SOut.bytes (o : SOut) : List w8 :=
  encU64 o.Err ++ encStr o.ErrKey ++ encU64 o.ErrRV ++ encStr o.ErrMsg ++ encStr o.Namespace ++
    encStr o.Name ++ encStr o.UID ++ encStr o.Value ++ encStr o.Node ++ encStr o.App ++ encU64 o.RV ++
    encStr o.Items ++ encU64 o.ListRV ++ encStr o.Continue ++ encBool o.HasRemaining ++
    encU64 o.Remaining ++ encStr o.WEvents ++ encBool o.WFailed ++ encBool o.Compacted

/-- The model answer of a Go `Output` `y` with the flag `c`. -/
def SOut.ofOut (y : Output) (c : Bool) : SOut :=
  { Err := y.Err', ErrKey := y.ErrKey', ErrRV := y.ErrRV', ErrMsg := y.ErrMsg', Namespace := y.Namespace', Name := y.Name', UID := y.UID', Value := y.Value', Node := y.Node', App := y.App', RV := y.RV', Items := y.Items', ListRV := y.ListRV', Continue := y.Continue', HasRemaining := y.HasRemaining', Remaining := y.Remaining', WEvents := y.WEvents', WFailed := y.WFailed', Compacted := c }

instance SOut.countable : Pos.Countable SOut :=
  .ofInjective (fun o : SOut => Pos.Countable.encode (o.Err, o.ErrKey, o.ErrRV, o.ErrMsg, o.Namespace, o.Name, o.UID, o.Value, o.Node, o.App, o.RV, o.Items, o.ListRV, o.Continue, o.HasRemaining, o.Remaining, o.WEvents, o.WFailed, o.Compacted))
    (fun a b h => by
      have h' := Pos.encode_inj h
      cases a; cases b; simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'; rfl)

instance Input.countable : Pos.Countable Input :=
  .ofInjective (fun x : Input => Pos.Countable.encode (x.Kind', x.Key', x.Val', x.Node', x.App', x.HasReject', x.Reject', x.NoOp', x.IgnoreNotFound', x.UID', x.HasPreUID', x.PreUID', x.HasPreRV', x.PreRV', x.UseCached', (x.Cached'.Namespace', x.Cached'.Name', x.Cached'.UID', x.Cached'.Value', x.Cached'.Node', x.Cached'.App', x.Cached'.ResourceVersion', x.Cached'.Annotated'), x.MinRV', x.ListKey', x.Recursive', x.Match', x.Field', x.SelNS', x.SelName', x.SelNode', x.SelApp', x.Limit', x.Client', x.WKey', x.SendInit', x.Bookmarks', x.Behavior', x.Skip'))
    (fun a b h => by
      have h' := Pos.encode_inj h
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _⟩, _⟩ := a
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _⟩, _⟩ := b
      simp only [Prod.mk.injEq] at h'
      simp only [h'])

/-- The bytes, total: those of a model value whose bytes fit in a slice, else none. -/
def cap63 (l : List w8) : List w8 := if l.length < 2 ^ 63 then l else []

theorem cap63_len (l : List w8) : (cap63 l).length < 2 ^ 63 := by
  unfold cap63; split <;> simp_all

theorem cap63_of (l : List w8) (h : l.length < 2 ^ 63) : cap63 l = l := by
  unfold cap63; simp [h]

/-- Which model answers are unknown ones (`IsUnknown`): a failed call's (`EOther`) or a failed watch's. -/
def SOut.isUnk (o : SOut) : Bool := Bool.or (o.Err == W64 4) o.WFailed

end bytes

section svc
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

/-- `Unknown(in)`'s value: a failed watch's output for a watch, a failed call's (`EOther`) otherwise. -/
def unkSO (i : Input) : github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOut :=
  if i.Kind' = W64 5 then ⟨{ (zero_val Output) with WFailed' := true }, false⟩
  else ⟨{ (zero_val Output) with Err' := W64 4 }, false⟩

/-- **The store's service** over the slot update `upd` (see the file header). -/
def storeSvc (upd : Input → (SOut → IProp GF) → IProp GF) : DoSvc GF Input SOut where
  ivAt x i := iprop(⌜x = interface.mkOk github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Input.ty #i⌝)
  ovAt v o := iprop(∃ y : Output,
    ⌜v = interface.mkOk github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Output.ty #y ∧
      SOut.ofOut y o.Compacted = o⌝ ∗
    {{ True }} (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.compacted)) (Val #y.Raw'))
      {{ RET #o.Compacted; True }})
  ivAt_persistent _ _ := by infer_instance
  ovAt_persistent _ _ := by infer_instance
  ovRcv v o := iprop(∃ so : github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOut,
    ⌜v = interface.mkOk github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOut.ty #so ∧
      SOut.ofOut so.Out' so.Compacted' = o⌝)
  ovRcv_persistent _ _ := by infer_instance
  encIn i := cap63 (inBytes i)
  encOut o := cap63 o.bytes
  encIn_len _ := cap63_len _
  encOut_len _ := cap63_len _
  unkAns _ _ := False
  encUnk _ := []
  encUnk_len _ := by simp
  upd := upd
  isWrite := isWriteL
  isUnk := SOut.isUnk
  unkOut i v := v = interface.mkOk github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOut.ty #(unkSO i)
  unkAns_out _ _ h := h.elim

end svc

end k8s_dist
end EtcdGrove
end Perennial

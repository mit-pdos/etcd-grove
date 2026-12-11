/-
Lean-first (no Rocq counterpart).

# `leasetiming`'s service: its wire and the skeleton `ltSvc`

`Codec()`'s encodings (`examples/etcd/dist/leasetiming`): an `Input` every field in order (`inputBytes`), an
`Output` likewise (`outputBytes`), in `enc`'s encodings, and their injectivity (`inputBytes_inj`,
`outputBytes_inj`: a decoder's accepted bytes are the encoding of the value it returns). Cut to a slice's length
(`inEnc`, `outEnc`, as kvremote's: an encoder returns its bytes in a slice, so the cut is never taken).

`ltSvc upd` (`notes/lease-timing-scw-proof.md`, "The service"): `remote`'s `Do` service of the machines, over the
fixed-value wire of boxed inputs and outputs (`boxIn`, `boxOut`); a Get (`Kind = KGet`, 0) is a read; the unknown
output is `Output{Unknown: true}` (`unkOutput`), and an output is an unknown one by its field `Unknown`. The update a
slot hands to the far side, `upd`, is a parameter: its content (lintest's AU over the register model, or the
pending token of an unknown write) needs the KV half of the node's invariant, blocked (#90).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ModelDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Defs
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.DoSvc

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open github_com.mit_pdos.etcd_grove.examples.lib.remote

section bytes
variable [GooseExts]

/-- **`Codec`'s `EncIn` bytes**: every field, in order. -/
def inputBytes (x : Input) : List w8 :=
  encU64 x.Kind' ++ encStr x.Key' ++ encStr x.Val' ++ encU64 x.TTL' ++ encU64 x.Wait'

/-- **`Codec`'s `EncOut` bytes**: every field, in order. -/
def outputBytes (o : Output) : List w8 :=
  encBool o.Unknown' ++ encU64 o.Ev' ++ encStr o.Val'

/-- `encStr_append_inj`, its bounds from the bytes' length. -/
private theorem encStr_append_inj' {s t : GoString} {r r' : List w8} (h : encStr s ++ r = encStr t ++ r')
    (hb : (encStr s ++ r).length < 2 ^ 64) : s = t ∧ r = r' := by
  have ht : (encStr t ++ r').length < 2 ^ 64 := h ▸ hb
  simp only [encStr, List.length_append] at hb ht
  exact encStr_append_inj h (by omega) (by omega)

theorem inputBytes_append_inj {a b : Input} {r r' : List w8}
    (h : inputBytes a ++ r = inputBytes b ++ r') (hb : (inputBytes a ++ r).length < 2 ^ 64) :
    a = b ∧ r = r' := by
  cases a; cases b; simp only [inputBytes, List.append_assoc] at h hb
  have hn := encU64_append_inj h
  clear h
  obtain ⟨rfl, h⟩ := hn
  have hn := encStr_append_inj' h
  clear h
  obtain ⟨rfl, h⟩ := hn (by simp only [List.length_append] at hb ⊢; omega)
  have hn := encStr_append_inj' h
  clear h
  obtain ⟨rfl, h⟩ := hn (by simp only [List.length_append] at hb ⊢; omega)
  have hn := encU64_append_inj h
  clear h
  obtain ⟨rfl, h⟩ := hn
  have hn := encU64_append_inj h
  clear h
  obtain ⟨rfl, h⟩ := hn
  exact ⟨rfl, h⟩

theorem outputBytes_append_inj {a b : Output} {r r' : List w8}
    (h : outputBytes a ++ r = outputBytes b ++ r') (hb : (outputBytes a ++ r).length < 2 ^ 64) :
    a = b ∧ r = r' := by
  cases a; cases b; simp only [outputBytes, List.append_assoc] at h hb
  have hn := encBool_append_inj h
  clear h
  obtain ⟨rfl, h⟩ := hn
  have hn := encU64_append_inj h
  clear h
  obtain ⟨rfl, h⟩ := hn
  have hn := encStr_append_inj' h
  clear h
  obtain ⟨rfl, h⟩ := hn (by simp only [List.length_append] at hb ⊢; omega)
  exact ⟨rfl, h⟩

/-- **An input's encoding is read back** (bytes that fit in a slice). -/
theorem inputBytes_inj {a b : Input} (h : inputBytes a = inputBytes b)
    (hb : (inputBytes a).length < 2 ^ 64) : a = b :=
  (inputBytes_append_inj (r := []) (r' := []) (by simpa using h) (by simpa using hb)).1

/-- **An output's encoding is read back** (bytes that fit in a slice). -/
theorem outputBytes_inj {a b : Output} (h : outputBytes a = outputBytes b)
    (hb : (outputBytes a).length < 2 ^ 64) : a = b :=
  (outputBytes_append_inj (r := []) (r' := []) (by simpa using h) (by simpa using hb)).1

/-- An input's bytes, cut to nothing past a slice's length (never: `EncIn` returns them in a slice). -/
def inEnc (x : Input) : List w8 :=
  if (inputBytes x).length < 2 ^ 63 then inputBytes x else []

/-- An output's bytes, likewise. -/
def outEnc (y : Output) : List w8 :=
  if (outputBytes y).length < 2 ^ 63 then outputBytes y else []

theorem inEnc_len (x : Input) : (inEnc x).length < 2 ^ 63 := by
  unfold inEnc; split
  · assumption
  · simp

theorem outEnc_len (y : Output) : (outEnc y).length < 2 ^ 63 := by
  unfold outEnc; split
  · assumption
  · simp

theorem inEnc_eq (x : Input) (h : (inputBytes x).length < 2 ^ 63) : inEnc x = inputBytes x := by
  simp [inEnc, h]

theorem outEnc_eq (y : Output) (h : (outputBytes y).length < 2 ^ 63) : outEnc y = outputBytes y := by
  simp [outEnc, h]

/-- Bytes a decoder accepted as `b`'s encoding were `a`'s: `a` is `b`. -/
theorem inEnc_dec {a b : Input} (h : inEnc a = inputBytes b) : a = b := by
  unfold inEnc at h
  split at h
  · exact inputBytes_inj h (by omega)
  · have := congrArg List.length h
    simp only [inputBytes, List.length_append, encU64_length, List.length_nil] at this
    omega

theorem outEnc_dec {a b : Output} (h : outEnc a = outputBytes b) : a = b := by
  unfold outEnc at h
  split at h
  · exact outputBytes_inj h (by omega)
  · have := congrArg List.length h
    simp only [outputBytes, List.length_append, encBool, List.length_singleton, encU64_length,
      List.length_nil] at this
    omega

/-- **The unknown output** (`Output{Unknown: true}`). -/
def unkOutput : Output := ⟨true, W64 0, []⟩

/-- An input is a write unless it is a Get (`IsRead`: `Kind == KGet`). -/
def ltIsWrite (x : Input) : Bool := !decide (x.Kind' = W64 0)

instance Input.countable : Pos.Countable Input :=
  .ofInjective (fun x : Input => Pos.Countable.encode (x.Kind', x.Key', x.Val', x.TTL', x.Wait'))
    (fun a b h => by
      cases a; cases b
      have := Pos.encode_inj h
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := this
      rfl)

instance Output.countable : Pos.Countable Output :=
  .ofInjective (fun o : Output => Pos.Countable.encode (o.Unknown', o.Ev', o.Val'))
    (fun a b h => by
      cases a; cases b
      have := Pos.encode_inj h
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      rfl)

end bytes

section svc
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- **The machines' `Do` service** (see the file header), its slot's update `upd` a parameter. -/
def ltSvc {GF : BundledGFunctors} (upd : Input → (Output → IProp GF) → IProp GF) : DoSvc GF Input Output where
  ivAt x i := iprop(⌜x = boxIn i⌝)
  ovAt v o := iprop(⌜v = boxOut o⌝)
  ivAt_persistent _ _ := BI.pure_persistent _
  ovAt_persistent _ _ := BI.pure_persistent _
  encIn := inEnc
  encOut := outEnc
  encIn_len := inEnc_len
  encOut_len := outEnc_len
  unkAns _ v := v = boxOut unkOutput
  encUnk _ := outEnc unkOutput
  encUnk_len _ := outEnc_len unkOutput
  upd := upd
  isWrite := ltIsWrite
  isUnk o := o.Unknown'

end svc

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
end Perennial

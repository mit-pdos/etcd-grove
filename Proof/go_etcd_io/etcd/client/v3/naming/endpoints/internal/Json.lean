/-
The JSON of client/v3/naming's `internal.Update` (an endpoint's value in etcd) in the encoding/json
model (#102 item 7): jsongen's same-package codec (`jenc_Update`, `jdec_Update`, generated into
`json_model_gen.go` by `etc/goose.py`'s `jsonmodel_roots`) as Lean functions of the value, for a nil
`Metadata`. `internal.updateJson op addr` is what `json.Marshal` writes: the members `Op` (a number),
`Addr` (a string) and `Metadata` (`null`), none with a tag. The claim that these are real encoding/json's
bytes is jsongen's.

For the decoder, a member of the object as data (`internal.UpdMember`): its key, its value and what it
sets. `updateJson_eq` writes `updateJson` as an object of members, `scanL_updateJson` says the scanner
(`Valid`) takes it whole, and `updFold_all` that its members decode to the value. An address comes back
unchanged when it is valid UTF-8 (`utf8Valid`; elsewhere `json.Marshal` itself writes U+FFFD);
`utf8Valid_of_ascii`: ASCII addresses are. Pure.
-/
module

public import Net.Proof.models_lab.jsoncodec.FlatObj
public import Net.Proof.models_lab.jsoncodec.Quote
public import Proof.unicode.utf8.ValidAscii
public import Code.go_etcd_io.etcd.client.v3.naming.endpoints.internal

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open models_lab.jsoncodec

/-- **`json.Marshal` of an `Update`** (value or pointer) with a nil `Metadata`. -/
def internal.updateJson (op : w8) (addr : GoString) : List w8 :=
  [W8 123] ++ go!"\"Op\":" ++ decU64 (W64 (uint.Z op)) ++ go!",\"Addr\":" ++ jsonQuote addr ++
    go!",\"Metadata\":" ++ go!"null" ++ [W8 125]

/-- A string of ASCII bytes is valid UTF-8 (so its JSON decodes back to it). -/
theorem internal.utf8Valid_of_ascii (s : List w8) (h : ∀ b ∈ s, b.toNat < 0x80) : utf8Valid s := by
  have := utf8ValidB_ascii_append s [] h
  rw [List.append_nil] at this
  unfold utf8Valid
  rw [this]; rfl

/-! ## The object's members -/

/-- A member of an `Update`'s JSON object. -/
inductive internal.UpdMember where
  | op (x : w8)
  | addr (s : GoString)
  | metadata

/-- Its key (the field's exact name). -/
def internal.UpdMember.key : internal.UpdMember → List w8
  | .op _ => go!"Op"
  | .addr _ => go!"Addr"
  | .metadata => go!"Metadata"

/-- Its value. -/
def internal.UpdMember.val : internal.UpdMember → membership.JVal
  | .op x => .num (uint.nat x)
  | .addr s => .str (quoteFrom s 0)
  | .metadata => .null

/-- Its value decodes back to what was written. -/
def internal.UpdMember.ok : internal.UpdMember → Prop
  | .addr s => utf8Valid s
  | _ => True

/-- An object's members, as keys and values. -/
def internal.updMs (ms : List internal.UpdMember) : List (List w8 × membership.JVal) :=
  ms.map fun m => (m.key, m.val)

theorem internal.UpdMember.key_plain (m : internal.UpdMember) : membership.plainStr m.key := by
  cases m <;> (unfold membership.plainStr JsonScan.okB internal.UpdMember.key; dsimp only; decide)

theorem internal.op_json (x : w8) :
    (internal.UpdMember.op x).val.json = decU64 (W64 (uint.Z x)) := by
  rw [decU64_eq_decN, show uint.nat (W64 (uint.Z x)) = uint.nat x by word]
  rfl

theorem internal.addr_json (s : GoString) : (internal.UpdMember.addr s).val.json = jsonQuote s := by
  simp [internal.UpdMember.val, membership.JVal.json, membership.jquoted, jsonQuote]

/-- `updateJson` is the object of its three members. -/
theorem internal.updateJson_eq (op : w8) (addr : GoString) :
    internal.updateJson op addr = membership.jobj (internal.updMs [.op op, .addr addr, .metadata]) := by
  unfold membership.jobj internal.updMs internal.updateJson
  simp only [List.map_cons, List.map_nil, membership.jmembers, internal.op_json, internal.addr_json]
  simp [internal.UpdMember.key, internal.UpdMember.val, membership.JVal.json, membership.jquoted]

/-- **The scanner takes `updateJson` whole**: `Valid` accepts it. -/
theorem internal.scanL_updateJson (op : w8) (addr : GoString) :
    JsonScan.scanL (internal.updateJson op addr) true = (0, (internal.updateJson op addr).length) := by
  rw [internal.updateJson_eq]
  refine membership.scanL_jobjQ _ ?_
  intro p hp
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hp
  refine ⟨m.key_plain, ?_⟩
  cases m with
  | addr s => exact membership.quoteFrom_okQ s
  | _ => trivial

section set
variable [GooseExts]

open go_etcd_io.etcd.client.v3.naming.endpoints in
/-- What decoding a member sets. -/
def internal.UpdMember.set (u : internal.Update) : internal.UpdMember → internal.Update
  | .op x => { u with Op' := x }
  | .addr s => { u with Addr' := s }
  | .metadata => u

open go_etcd_io.etcd.client.v3.naming.endpoints in
/-- The members decoded in order into `u`. -/
def internal.updFold (ms : List internal.UpdMember) (u : internal.Update) : internal.Update :=
  ms.foldl internal.UpdMember.set u

open go_etcd_io.etcd.client.v3.naming.endpoints in
theorem internal.UpdMember.set_metadata (u : internal.Update) (m : internal.UpdMember) :
    (internal.UpdMember.set u m).Metadata' = u.Metadata' := by
  cases m <;> rfl

open go_etcd_io.etcd.client.v3.naming.endpoints in
/-- `updateJson op addr` decodes to `op` and `addr`, whatever `u` held; `Metadata` is kept. -/
theorem internal.updFold_all (op : w8) (addr : GoString) (u : internal.Update) :
    internal.updFold [.op op, .addr addr, .metadata] u = ⟨op, addr, u.Metadata'⟩ := rfl

end set

end EtcdGrove
end Perennial

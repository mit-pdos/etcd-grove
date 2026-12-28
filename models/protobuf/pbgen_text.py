"""pbgen's text core: a message's `String()`, plain Go code per message type, from a schema dump.

Trusted, as pbgen_core.py is (whose Schema it reads, with its subset and refusals): that the emitted
methods write what protobuf-go v1.36.12 writes, for every schema accepted. The rest of the text mode
(`pbgen.py --pbtext`, the tests) is untrusted; `models/pbdesc` and `models/pbtext` are trusted with it.

THE CLAIM. A generated message's String() is protoimpl.X.MessageStringOf (internal/impl/
api_export.go:175), prototext.MarshalOptions{Multiline: false}.Format. For a message type T of the
schema, `(*T).PbModelText()` is Format(m) (encoding/prototext/encode.go:92-101), reading what it reads
and writing nothing the program sees, and panicking where it does (only on unknown fields the decoder does
not leave: pbtext's WriteUnknown). (Format does one write the method does not: ProtoReflect()
atomically stores the message's `state`, its type's MessageInfo, always the same value, which only protobuf-go
reads. The binary methods leave out the same store.) internal/detrand's extra space is a choice at each place it may be
(pbtext.Choose). T's fields are the descriptor's, in declaration order (order.IndexNameFieldOrder,
internal/order/order.go:51-62), not in number order as the binary codec's:

  - a nil *T: `<nil>` at the top (Format, encode.go:93-95); as a field, an element or a oneof's
    message, a message with no field: `name:{}`.
  - a field is written if set (the message's Range, internal/impl/message_reflect_gen.go:175-196, by
    message_reflect_field.go's `has`): a repeated one if not empty; a message if not nil; one with
    explicit presence if not nil; another scalar or enum if not zero, a string or bytes if not
    empty; a oneof's member if the holder has a non-nil wrapper of its type, whatever its value.
  - its name is the field's (TextName: groups and extensions, whose names differ, are refused),
    written again for every element of a repeated field (marshalList, encode.go:268-276; packed or
    not); its value is by kind (marshalSingular, 216-265): a bool, integer, string or bytes by
    pbtext's encoder; an enum by the name of the first declared value with its number, else the
    number (Values().ByNumber, internal/filedesc/desc_list_gen.go:75-101); a message in {}.
  - then the unknown fields (marshalMessage, encode.go:193-196; marshalUnknown, 305-342).

Refused, besides what Schema refuses (float and double, maps, groups, extensions, editions, ...):
google.protobuf.Any, which prototext expands through the registry (encode.go:173-179).

LIMITATION: recursion depth. Format and the methods recurse once per nested message, and Go's runtime ends the
program ("stack overflow", not a panic) on a cyclic or very deeply nested one; Goose's semantics has no
stack limit, so nothing proved of the methods excludes that. The decoder refuses messages nested more than
10000 deep, so etcd's messages are unaffected.

THE LEGACY TYPES (`legacy` in the toml): structs with `protobuf:"..."` tags that no protoc-gen-go
generated (etcd's loggablePutRequest and loggableValueCompare), whose String() is github.com/golang/
protobuf v1.5.4's proto.CompactTextString. protobuf-go derives a descriptor from the tags (models/pbdesc
reads that one). `(*T).PbModelCompactText()` is CompactTextString(m) (proto/text_encode.go:61-106, its own
writer, not prototext: writeMessage, 261-352, compact): `<nil>` for a nil *T; else each field that is
set, in declaration order: `name:value` and a space, the last one included; integers in decimal, a
bool as true or false, strings and bytes quoted (pbtext.AppendCompactString), an enum as above. No
choice, no panic. Accepted: only singular integer, bool, string, bytes and enum fields with implicit
presence, in a struct with no other exported field, no unknown fields and no MarshalText.
"""

from pbgen_core import REFLECT_GO, SCALARS, Local, PbRefused, ind, zero_test

PBTEXT_TAG = "//go:build goose || pbmodel"
ANY = "google.protobuf.Any"

INTS = {k for k, v in SCALARS.items() if v[0] in ("int32", "int64")}
UINTS = {k for k, v in SCALARS.items() if v[0] in ("uint32", "uint64")}


def go_str(s):
    """A Go literal of a protobuf identifier."""
    if not (s.replace("_", "a").isalnum() and s.isascii()):
        raise PbRefused([f"name {s!r}: not a protobuf identifier"])
    return f'"{s}"'


def enum_switch(values, x, known, unknown):
    """A Go switch on enum value x: known(name) for a declared number (its first name), else unknown."""
    names = {}
    for v in values:
        names.setdefault(v["number"], v["name"])
    out = [f"switch {x} {{"]
    for num, name in names.items():
        out += [f"case {num}:", "\t" + known(name)]
    return out + ["default:", "\t" + unknown, "}"]


class TextSchema:
    """What the text needs beyond S = Schema(dump, ..., pbmodel=True): order: message -> its fields
    in declaration order; values: enum's full name -> its declared values; legacy: the legacy types'
    dumps by package."""

    def __init__(self, S, dump):
        why = []
        self.S = S
        self.values = {e["full_name"]: e["values"] for e in dump["enums"]}
        msgs = {d["full_name"]: d for d in dump["messages"]}
        self.order, self.enum = {}, {}
        for n in S.names:
            d = msgs[S.full[n]]
            if S.full[n] == ANY:
                why.append(f"message {ANY}: expanded through the registry (outside the text mode)")
            by_num = {f.num: f for f in S.m[n]}
            self.order[n] = [by_num[f["number"]] for f in d["fields"]]
            for f in d["fields"]:
                self.enum[n, f["number"]] = f.get("enum")
        self.legacy = {}
        for d in dump.get("legacy", []):
            self._check_legacy(d, why)
            self.legacy.setdefault(d["go"]["pkg"], []).append(d)
        if why:
            raise PbRefused(why)

    @staticmethod
    def _check_legacy(d, why):
        where = f"legacy type {d['go']['pkg']}.{d['go']['name']}"
        if d["go_text_marshaler"]:
            why.append(f"{where}: a MarshalText method")
        if d["go_unknown_fields"] or d["go_hidden"] or d["go_extra"] or d["oneofs"] or d["extension_ranges"]:
            why.append(f"{where}: unknown fields, hidden or other exported fields, oneofs or extensions")
        for x in d["go_pbmodel_methods"]:
            why.append(f"{where}: a method {x} of the generated methods' prefix PbModel")
        for f in d["fields"]:
            g = f.get("go_elem")
            want = f"{g['pkg_name']}.{g['name']}" if f["kind"] == "enum" and g else REFLECT_GO.get(f["kind"])
            if f["cardinality"] != "optional" or f["has_presence"] or want is None:
                why.append(f"{where}: field {f['name']}: {f['cardinality']} {f['kind']}, not a singular "
                           "scalar or enum with implicit presence")
            elif f["go_type"] != want or not f["go_field"]:
                why.append(f"{where}: field {f['name']}: Go type {f['go_type']}, expected {want}")


def value_lines(T, n, f, x):
    """Go statements writing element value x of field f of message n (marshalSingular)."""
    if f.cat == "message":
        return ["e.StartMessage()", f"{x}.PbModelTextFields(e)", "e.EndMessage()"]
    if f.cat == "enum":
        return enum_switch(T.values[T.enum[n, f.num]], x, lambda s: f"e.WriteLiteral({go_str(s)})",
                           f"e.WriteInt(int64({x}))")
    if f.kind in INTS:
        return [f"e.WriteInt(int64({x}))"]
    if f.kind in UINTS:
        return [f"e.WriteUint(uint64({x}))"]
    return [{"bool": f"e.WriteBool({x})", "string": f"e.WriteString({x})",
             "bytes": f"e.WriteString(string({x}))"}[f.kind]]


def field_lines(T, n, f, L):
    """Go statements writing field f of *m, if it is set."""
    name = f"e.WriteName({go_str(f.proto_name)})"
    put = lambda x: ind([name] + value_lines(T, n, f, x))
    if f.oneof is not None:
        return [f"switch o := m.{f.holder}.(type) {{", f"case *{L(f.wrapper)}:", "\tif o != nil {"] + \
            ind(put(f"o.{f.name}")) + ["\t}", "}"]
    x = f.x()
    if f.rep:
        return [f"for _, v := range {x} {{"] + put("v") + ["}"]
    if f.cat == "message":
        return [f"if {x} != nil {{"] + put(x) + ["}"]
    if f.pres:
        return [f"if {x} != nil {{"] + put(x if f.kind == "bytes" else f"*{x}") + ["}"]
    return [f"if {zero_test(f, x)} {{"] + put(x) + ["}"]


def message_text(T, n, L):
    t = L(n)
    out = [f"// PbModelText is m.String(): prototext.MarshalOptions{{Multiline: false}}.Format(m)",
           "// (encoding/prototext/encode.go:92-101).",
           f"func (m *{t}) PbModelText() string {{",
           "\tif m == nil {", '\t\treturn "<nil>"', "\t}",
           "\te := pbmodeltext.NewEncoder()", "\tm.PbModelTextFields(e)", "\treturn e.String()", "}", "",
           "// PbModelTextFields writes *m's set fields in declaration order, then its unknown fields",
           "// (encoder.marshalMessage, encode.go:162-199); nothing for a nil m.",
           f"func (m *{t}) PbModelTextFields(e *pbmodeltext.Encoder) {{",
           "\tif m == nil {", "\t\treturn", "\t}"]
    for f in T.order[n]:
        out += ind(field_lines(T, n, f, L))
    return out + ["\te.WriteUnknown(m.unknownFields)", "}", ""]


def legacy_value_lines(T, f, x):
    """Go statements appending value x of legacy field f to b (writeSingularValue)."""
    if f["kind"] == "enum":
        return enum_switch(T.values[f["enum"]], x, lambda s: f"b = append(b, {go_str(s)}...)",
                           f"b = pbmodelstrconv.AppendInt(b, int64({x}), 10)")
    if f["kind"] in INTS:
        return [f"b = pbmodelstrconv.AppendInt(b, int64({x}), 10)"]
    if f["kind"] in UINTS:
        return [f"b = pbmodelstrconv.AppendUint(b, uint64({x}), 10)"]
    if f["kind"] == "bool":
        return [f"b = pbmodelstrconv.AppendBool(b, {x})"]
    return [f"b = pbmodeltext.AppendCompactString(b, string({x}))"]


def legacy_text(T, d):
    out = ["// PbModelCompactText is proto.CompactTextString(m) of github.com/golang/protobuf v1.5.4",
           "// (proto/text_encode.go:106).",
           f"func (m *{d['go']['name']}) PbModelCompactText() string {{",
           "\tif m == nil {", '\t\treturn "<nil>"', "\t}", "\tb := make([]byte, 0)"]
    for f in d["fields"]:
        x = f"m.{f['go_field']}"
        test = f"len({x}) > 0" if f["kind"] in ("string", "bytes") else x if f["kind"] == "bool" else f"{x} != 0"
        out += ind([f"if {test} {{", f"\tb = append(b, {go_str(f['name'])}...)", "\tb = append(b, ':')"] +
                   ind(legacy_value_lines(T, f, x)) + ["\tb = append(b, ' ')", "}"])
    return out + ["\treturn string(b)", "}", ""]


PBTEXT_DOC = """// The text format of this package's message types (String), derived by models/protobuf/pbgen.py
// (its text mode) from their descriptors, for the protobuf model. The trusted claim is the
// generator's (models/protobuf/pbgen_text.py's doc): each method is the function of protobuf-go v1.36.12
// or golang/protobuf v1.5.4 it names, on this type, panics included; protobuf-go's extra spaces,
// fixed per binary, are choices (pbtext.Choose). Built only for the model (tags goose, pbmodel); no
// init, no package variable; methods only, all named PbModel*."""


def pbtext_go(T, path, header, go_name):
    """pbtext_gen.go for Go package `path`."""
    S = T.S
    L = Local(S, path)
    body = []
    for n in S.names:
        if S.pkg[n] == path:
            body += [f"// --- {S.full[n]}", ""] + message_text(T, n, L)
    for d in T.legacy.get(path, []):
        body += [f"// --- {d['go']['name']} (legacy)", ""] + legacy_text(T, d)
    text = "\n".join(body)
    imps = ['\tpbmodeltext "models.lab/pbtext"'] + \
        (['\tpbmodelstrconv "strconv"'] if "pbmodelstrconv." in text else [])
    return (header + PBTEXT_TAG + "\n\n" + f"package {go_name}\n\nimport (\n" + "\n".join(imps) +
            "\n)\n\n" + PBTEXT_DOC + "\n\n" + text)

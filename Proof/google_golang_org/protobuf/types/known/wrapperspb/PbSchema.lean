/-
**The schemas of protobuf's `wrapperspb` message types** (#37 S4.3, 2026-12-04): the level schema
(`FieldSchema`, `UfWire.lean`) of `google.protobuf.StringValue`, for its wire content
(`PbStringValueWire.lean`), **trusted** as `PbSchemaEtcd.lean`'s are (read it against
`google/protobuf/wrappers.proto` and the Go descriptor: an over-declared schema makes D1 false, an
under-declared one D2), and generated the same way, from the registered descriptors (`models/pbdesc`), by
`etc/gen-pbschema.py` between its marker lines (target `wrapperspb`, `TYPES_WRAPPERSPB`; `--check` in
`etc/gates.sh`).

As `PbSchemaEtcd.lean`'s, these schemas have no arm in `pbSchemaOf`: `pbMsg` of these types claims
`ufWire []`, and each wire content states its unknown fields' validity at its schema here. Pure: no Go type.
-/
module

public import Proof.google_golang_org.protobuf.proto.UfWire

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

-- BEGIN etc/gen-pbschema.py (from the registered descriptors, models/pbdesc: do not edit, rerun it)

/-- `google.protobuf.StringValue` (`google/protobuf/wrappers.proto`, proto3): 1 `value` (optional
string). -/
def WrappersPb.strValSchema : FieldSchema := [(1, [2])]

-- END etc/gen-pbschema.py

end EtcdGrove
end Perennial

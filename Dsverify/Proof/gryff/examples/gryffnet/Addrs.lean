/-
The gryff kit's addresses: the client machines' (`ClientAddrs()`), the list the statement's
`gryffKitAddrs` is (`TopLevelDefs.lean`); the kit's specs (`KitSpecs.lean`) import it.
-/
module

public import Perennial.Std.ByteString

@[expose] public section

noncomputable section

namespace Perennial

namespace gryff.examples.gryffnet

/-- The client machines' addresses (`ClientAddrs()`). -/
def clientAddrs : List GoString :=
  [go!"127.0.0.1:7511", go!"127.0.0.1:7512", go!"127.0.0.1:7513", go!"127.0.0.1:7514",
   go!"127.0.0.1:7515", go!"127.0.0.1:7516"]

end gryff.examples.gryffnet

end Perennial

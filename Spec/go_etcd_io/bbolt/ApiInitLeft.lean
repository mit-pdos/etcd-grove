/- Lean-first (no Rocq counterpart).

# The bytes an interrupted `init` can leave, as the API's vocabulary (B4 S1, 2026-12-04)

`initLeft bs`: the bytes `bs` of a database file are what a crash inside `init` can leave and what a writable
`Open` initializes again: at most four pages, every byte zero or the byte `init` writes there (`initPartial`), and
neither meta page a valid meta over the pages it names (`metaOverPages`, the fork's `validMetaOverPages`). Sealed
over bbolt's internal `initPartial` (`Open/InitImage.lean`) and `metaOverPages` (`DB__validMetaOverPages.lean`):
a client (the server's first-start leftovers, `etcdserver/BootLeft.lean`) names it, never unfolds it.

Why these bytes, at bbolt's pin (`c7bf5a9`, `etc/goose.py`): `init` writes the freelist and root pages (pages 2
and 3) with zero metas and `fdatasync`s, then the two metas and `fdatasync`s (fork `ea5656d`). A crash before the
first sync keeps any subset of the first write's bytes, with zero metas; a crash between the syncs keeps pages 2
and 3 whole and any subset of the metas' bytes, which validates for neither meta unless that meta's 64 checksummed
bytes are all new (then the file is a database, `fileHoldsMDur`, not this). `needsInit` (`db.go`, the fork's
`2c660ee`) returns `true` on exactly such bytes: size at most four pages, every byte zero or `initImage`'s, no meta
valid over its pages (its proved spec, `DB.needsInit.spec`, states both directions since #85 A4, 2026-12-10).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.GooseLang.Ext
import Proof.go_etcd_io.bbolt.Open.InitImage
import Spec.go_etcd_io.bbolt.DB__validMetaOverPages

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

section vocab
variable [GooseExts]

/-- **The bytes `bs` are what an interrupted `init` leaves, and a writable `Open` initializes them again**
(see the file header): `initPartial bs` and no meta page valid over the pages it names. -/
@[no_expose] def initLeft (bs : List w8) : Prop :=
  initPartial bs ∧ ∀ k < 2, ¬ metaOverPages bs k

end vocab

end bbolt
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart).

`json.Marshal` of a continue token (stage 7e-2, `notes/k8s-7e-2-draft.md` §5.4): its output as a
function of the token's two varying fields (`storage.EncodeContinue`'s
`&continueToken{APIVersion: "meta.k8s.io/v1", ResourceVersion: rv, StartKey: start}`), over the codec
helpers' `jsonQuote` and `decI64`. Until 2026-12-23 an opaque function. No property of
it is used (no injectivity: JSON replaces invalid UTF-8 by U+FFFD, `notes/k8s-7e-2-attack.md` T14).
-/
module

public import Net.Proof.models_lab.jsoncodec.Quote
public import Net.Proof.models_lab.jsoncodec.DecInt

@[expose] public section

namespace Perennial
namespace encoding.json

open models_lab.jsoncodec

/-- `json.Marshal(&continueToken{APIVersion: "meta.k8s.io/v1", ResourceVersion: rv, StartKey:
start})`'s bytes. -/
noncomputable def tokJson (rv : w64) (start : GoString) : GoString :=
  [W8 123] ++ go!"\"v\":" ++ jsonQuote go!"meta.k8s.io/v1" ++ go!",\"rv\":" ++ decI64 rv ++
    go!",\"start\":" ++ jsonQuote start ++ [W8 125]

end encoding.json
end Perennial

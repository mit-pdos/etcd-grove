# Reflection (`reflect`, `internal/reflectlite`, `errors.As`): where things are

Lean-first. Thread: etcd-grove#40. Go's reflection is Perennial's GooseLang extension `reflectExt`
(`Perennial/GooseLang/Ext/Reflect/Impl.lean`: stateless, a defined step relation over the machine's
`GoTypeFns`), under Perennial's Go models of `reflect` and `internal/reflectlite`; `errors.As` is real
Go over the reflectlite model. Approved by Upamanyu 2026-11-28 (#40 7247359011, D1–D7; Perennial
PR mit-pdos/perennial#717).

- **Here:** every program's closed list of extensions has `reflectExt` last (`<list>_hasReflect`);
  `Robustness.goExts` (`Robustness/GoExts.lean`) is the list of a program with no other extension;
  results take `[HasExt reflectExt]` per theorem where their callee closure needs it
  (`etc/link_exts.py`); so do the interim `*_dist` axioms of etcd_safe's deployment (D6: all but
  `NewPeerHandler_dist`, whose `etcdhttp` is untranslated, so its code steps no reflection operation).
- **Deferred operations (for the S1–S3 planners):** D1 removed the unused trusted surface of the
  extension: ten `TypeQuery` rows (`numTypeArgs, key, chanDir, fieldName, fieldEmbedded, numIn,
  inType, numOut, outType, variadic`), the `FuncResolveAt` shapes `slice`/`map`/`ptr`/`chan`, and the
  operations `FieldRefAt`/`ArraySliceAt`. Their exact text, what each is for (the `reflect` API and
  the stage, S1/S2/S3/S7), the design decisions and review findings, and the known gaps for re-adding
  them (type identity of unnamed composite types for `Value.Set`; no method rows, method values or
  `CallAt`) are in Perennial's **`notes/reflect-deferred.md`**; the state before the removal is
  Perennial branch **`reflect-ext-full/2026-11-28`** (`a1088e4c5`).

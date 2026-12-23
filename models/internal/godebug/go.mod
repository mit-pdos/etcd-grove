// The Go model of the standard library's internal/godebug (Code/internal/godebug.toml's [model] table):
// files of package godebug, spliced into the real package by goose (`goose model-overlay` for go
// build/test). This module is never built; it keeps the files out of models.lab's `./...`, where they
// would not compile as a package of their own path.
module models.lab/stdmodels/godebug

go 1.27

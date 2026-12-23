// The Go model of internal/godebug (go1.27.3) over syscall.Getenv, whose own model reads the environment the
// program was launched with (the file extension's OsState.env): the declarations Code/internal/godebug.toml's
// [model] table replaces (#102 item 9, T4, 2026-12-22). Only net/url's two settings are modelled.

package godebug

import (
	"internal/gomodel"
	"syscall"
)

// MODEL: Value (godebug.go:157), of the settings net/url reads, urlmaxqueryparams and urlstrictcolons; any other
// is not modelled (Value panics for a name internal/godebugs does not list). Go keeps each setting's value in a
// cache, which update fills from the binary's default GODEBUG and the $GODEBUG variable, the variable's settings
// taking precedence; the model reads the variable at every call. It returns what Go returns because:
//
//   - The cache follows the variable. The runtime calls update once at start-up (setUpdate, runtime/runtime.go's
//     godebug_setUpdate) and again only when the program changes its environment (os.Setenv, Unsetenv, Clearenv:
//     syscall_runtimeSetenv and syscall_runtimeUnsetenv, godebugNotify), for which the model has no step. Of several
//     GODEBUG variables both the runtime and syscall.Getenv read the first.
//   - The default sets neither name. The go command builds it from the main module's go line and godebug lines
//     (a go.work's, in a workspace) and the main package's //go:debug lines; a go line below a setting's Changed
//     version adds the setting's old value. internal/godebugs/table.go: urlmaxqueryparams changed in 1.24,
//     urlstrictcolons in 1.26, and examples/go.mod says go 1.27 with no godebug line. REVISIT this model if a
//     verified program's go or godebug lines change (go.mod or go.work), or it gets a //go:debug line (etc/goose.py
//     --check refuses what would set either). Assumed, not checked: the programs are built in module mode and without
//     -ldflags=-X=runtime.godebugDefault.
//
// Go may also write a "[bisect-match ...]" line to standard error for a setting with a pattern: not modelled,
// as nothing modelled reads it.
func (s *Setting) Value() string {
	name := s.name
	if name != "urlmaxqueryparams" && name != "urlstrictcolons" {
		gomodel.Stuck()
	}
	env, _ := syscall.Getenv("GODEBUG")
	return modelSetting(env, name)
}

// modelSetting is the value of the setting name in the GODEBUG string env, k=v,k2=v2,...: parse's scan
// (godebug.go), backward, so that the last of several settings of name counts. A value text#pattern enables the
// setting only for the call stacks that match the pattern (internal/bisect): Go returns the text for those and ""
// for the others. The model returns either, whichever the stack: it has more behaviours than Go here, never
// fewer.
func modelSetting(env string, name string) string {
	end := len(env)
	eq := -1
	for i := end - 1; i >= -1; i-- {
		if i == -1 || env[i] == ',' {
			if eq >= 0 && env[i+1:eq] == name {
				arg := env[eq+1 : end]
				for j := 0; j < len(arg); j++ {
					if arg[j] == '#' {
						if gomodel.Choose() {
							return ""
						}
						return arg[:j]
					}
				}
				return arg
			}
			eq = -1
			end = i
		} else if env[i] == '=' {
			eq = i
		}
	}
	return ""
}

// MODEL: IncNonDefault (godebug.go:121) counts one use of a non-default behaviour in a runtime/metrics counter,
// registering the counter the first time. The model does nothing: nothing modelled reads runtime/metrics. (Go
// panics if the setting is unlisted or opaque, or if Value was never called; net/url's two are listed and not
// opaque, and net/url calls Value first.)
func (s *Setting) IncNonDefault() {
	if s.name != "urlmaxqueryparams" && s.name != "urlstrictcolons" {
		gomodel.Stuck()
	}
}

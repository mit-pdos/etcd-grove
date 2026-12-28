// Package toycarriersleak is global-readers' self-test of -carriers' step 1: each Leak function makes a value of a carrier
// type (the flag set, a flag's value) a value of another type, after which no root is safe. -entries picks which run.
package toycarriersleak

import (
	"flag"
	"fmt"
	"time"
	"unsafe"
)

var V = 5 * time.Second

type config struct{ fs *flag.FlagSet }

var cfg = &config{fs: flag.NewFlagSet("toy", flag.ContinueOnError)}

var (
	Sink any
	Str  fmt.Stringer
	Ptr  unsafe.Pointer
)

func Setup() { cfg.fs.DurationVar(&V, "v", time.Second, "") }

func OKEntry() { Setup(); _ = cfg.fs.Parse(nil) }

func LeakAny() { Setup(); Sink = cfg.fs.Lookup("v").Value }

func LeakStringer() { Setup(); Str = cfg.fs.Lookup("v").Value }

func LeakConfig() { Sink = cfg }

func LeakAssert() {
	Setup()
	if s, ok := cfg.fs.Lookup("v").Value.(fmt.Stringer); ok {
		Str = s
	}
}

func LeakUnsafe() { Ptr = unsafe.Pointer(cfg.fs) }

func LeakPrint() { println(cfg.fs) }

// calls LeakAny, through an edge the test cuts
func LeakCut() { OKEntry(); LeakAny() }

func CleanFormat() string { return fmt.Sprint(time.Second) }

package main

import (
	"go/types"
	"os"
	"os/exec"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
)

const td = "github.com/mit-pdos/etcd-grove/etc/global-readers/testdata/"

func TestToy(t *testing.T)  { check(t, td+"toy", 13, 5) }
func TestToy2(t *testing.T) { check(t, td+"toy2", 1, 1) }

func check(t *testing.T, toy string, reads, cleans int) {
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax}, toy)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatal(err)
	}
	var read, clean []string
	s := pkgs[0].Types.Scope()
	for _, n := range s.Names() {
		if _, ok := s.Lookup(n).(*types.Func); !ok {
			continue
		}
		if strings.HasPrefix(n, "Read") {
			read = append(read, toy+"."+n)
		} else if strings.HasPrefix(n, "Clean") {
			clean = append(clean, toy+"."+n)
		}
	}
	if len(read) != reads || len(clean) != cleans {
		t.Fatal(read, clean)
	}
	v := []string{toy + ".V"}
	if got := run(pkgs, v, clean, read, false, "", nil); got != 0 {
		t.Error("status", got)
	}
	// every Read function is a failure as a root, and a Clean one as a control
	for _, r := range read {
		if run(pkgs, v, []string{r}, nil, false, "", nil) != 1 {
			t.Error("missed", r)
		}
	}
	if run(pkgs, v, nil, clean[:1], false, "", nil) != 1 {
		t.Error("a clean control must fail")
	}
}

// Bad functions leave or set the field nil, OK functions do not.
func TestField(t *testing.T) {
	toy := td + "toyfield"
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax}, toy)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatal(err)
	}
	n := 0
	for _, f := range pkgs[0].Types.Scope().Names() {
		want := 0
		if strings.HasPrefix(f, "Bad") {
			want = 1
		} else if !strings.HasPrefix(f, "OK") {
			continue
		}
		n++
		if got := run(pkgs, nil, []string{toy + "." + f}, nil, false, toy+".S.H", nil); got != want {
			t.Error(f, got)
		}
	}
	if n != 14 {
		t.Error("functions", n)
	}
}

func TestVet(t *testing.T) {
	if out, err := exec.Command("go", "vet", ".").CombinedOutput(); err != nil {
		t.Fatalf("%s", out)
	}
}

// Bad functions call Set or write S.F, OK functions do not.
func TestNames(t *testing.T) {
	checkNames(t, td+"toynames", 16)
	checkNames(t, td+"toyinit", 2)
}

func checkNames(t *testing.T, toy string, want int) {
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax}, toy)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatal(err)
	}
	n := 0
	for _, f := range pkgs[0].Types.Scope().Names() {
		bad := strings.HasPrefix(f, "Bad")
		if !bad && !strings.HasPrefix(f, "OK") {
			continue
		}
		n++
		names := [][]string{{toy + ".Set"}, {toy + ".S.F"}}
		if got := run(pkgs, nil, []string{toy + "." + f}, nil, false, "", nil, names...); (got == 1) != bad || got > 1 {
			t.Error(f, got)
		}
		if got := run(pkgs, nil, nil, []string{toy + "." + f}, false, "", nil, names...); (got == 0) != bad {
			t.Error("control", f, got)
		}
	}
	if n != want {
		t.Error("functions", n)
	}
}

// A function named in -cut is not entered by a root, and is by a control.
func TestCut(t *testing.T) {
	toy := td + "toynames"
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax}, toy)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatal(err)
	}
	r := []string{toy + ".BadCut"}
	set, f, cut := []string{toy + ".Set"}, []string{toy + ".S.F"}, []string{toy + ".cutHere"}
	if run(pkgs, nil, r, r, false, "", nil, set, f, cut) != 0 || run(pkgs, nil, r, r, false, "", nil, set, f) != 1 {
		t.Error("cut")
	}
}

// Bad functions reach a function that mentions a variable of table, whose initializers do not count; OK functions do not.
func TestVarsOf(t *testing.T) {
	toy := td + "toyvars"
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax}, toy)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatal(err)
	}
	n, of := 0, []string{toy + "/table"}
	for _, f := range append(pkgs[0].Types.Scope().Names(), "init") {
		bad := strings.HasPrefix(f, "Bad")
		if !bad && !strings.HasPrefix(f, "OK") && f != "init" {
			continue
		}
		n++
		if got := run(pkgs, nil, []string{toy + "." + f}, nil, false, "", nil, nil, nil, nil, of); (got == 1) != bad || got > 1 {
			t.Error(f, got)
		}
		if got := run(pkgs, nil, nil, []string{toy + "." + f}, false, "", nil, nil, nil, nil, of); (got == 0) != bad {
			t.Error("control", f, got)
		}
	}
	if n != 11 {
		t.Error("functions", n)
	}
	if run(pkgs, nil, []string{toy + ".BadCut"}, nil, false, "", nil, nil, nil, []string{toy + ".cutHere"}, of) != 0 {
		t.Error("cut")
	}
	if run(pkgs, nil, []string{toy + ".OKCall"}, nil, false, "", nil, nil, nil, nil, []string{toy}) != 2 {
		t.Error("a package without variables must be an error")
	}
}

// -whole: Bad functions reach a function that mentions a variable of table, OKNew functions do not; without -whole both are reported.
func TestWhole(t *testing.T) {
	toy := td + "toywhole"
	assumed = []string{toy + ".C.Scheme!=https", toy + ".OKNewAssume>" + toy + ".isOK==true"}
	checked = []string{toy + ".C.Nil==", toy + ".C.Name==", toy + ".C.On==", toy + ".C.Set==", toy + ".C.Addr==", toy + ".P.Name=="}
	defer func() { assumed, checked = nil, nil }()
	checkWhole(t, toy, 44, toy+".cutHere>"+toy+".dirty")
}

func TestOnce(t *testing.T) { checkWhole(t, td+"toyonce", 4) }

func TestHanded(t *testing.T) { checkWhole(t, td+"toyhanded", 6) }

func checkWhole(t *testing.T, toy string, want int, cut ...string) {
	defer func() { wholeProgram = false }()
	of := []string{td + "toywhole/table"}
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax}, toy)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatal(err)
	}
	n := 0
	for _, f := range pkgs[0].Types.Scope().Names() {
		bad, isNew := strings.HasPrefix(f, "Bad"), strings.HasPrefix(f, "OKNew")
		if !bad && !isNew {
			continue
		}
		n++
		wholeProgram = true
		if got := run(pkgs, nil, []string{toy + "." + f}, nil, false, "", nil, nil, nil, cut, of); (got == 1) != bad || got > 1 {
			t.Error(f, got)
		}
		wholeProgram = false
		if got := run(pkgs, nil, []string{toy + "." + f}, nil, false, "", nil, nil, nil, nil, of); got != 1 {
			t.Error("without -whole", f, got)
		}
	}
	if n != want {
		t.Error("functions", n)
	}
}

func TestLeft(t *testing.T) {
	defer func() { wholeProgram = false }()
	wholeProgram = true
	toy := td + "toyleft"
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax}, toy)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatal(err)
	}
	for f, want := range map[string]int{"BadSend": 1, "BadNothing": 1, "NotEntry": 2} {
		if got := run(pkgs, nil, []string{toy + "." + f}, nil, false, "", nil, nil, nil, nil, []string{td + "toywhole/table"}); got != want {
			t.Error(f, got)
		}
	}
}

// -values: Read functions may load V, Clean ones do not; without -values the CleanNew ones are reported.
func TestValues(t *testing.T) {
	toy := td + "toyvalues"
	defer func() { byValues = false }()
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax}, toy)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatal(err)
	}
	n, more := 0, 0
	for _, f := range pkgs[0].Types.Scope().Names() {
		read := strings.HasPrefix(f, "Read")
		if !read && !strings.HasPrefix(f, "CleanNew") {
			continue
		}
		n++
		byValues = true
		if got := run(pkgs, []string{toy + ".V"}, []string{toy + "." + f}, nil, false, "", nil); (got == 1) != read || got > 1 {
			t.Error(f, got)
		}
		byValues = false
		if got := run(pkgs, []string{toy + ".V"}, []string{toy + "." + f}, nil, false, "", nil); got == 1 && !read {
			more++
		}
	}
	if n != 37 || more == 0 {
		t.Error("functions", n, "more precise for", more)
	}
}

// -values keeps what the other rules find: the toys of the other tests.
func TestValuesOnOthers(t *testing.T) {
	byValues = true
	defer func() { byValues = false }()
	TestToy(t)
	TestToy2(t)
}

// -bodies: whether a function with a translated body reads; -options, -callers: whether each made value has the option.
func TestBodies(t *testing.T) {
	toy := td + "toybodies"
	bodiesFile = t.TempDir() + "/bodies"
	list := ""
	for _, f := range []string{"BodyReads", "T.BodyMethod", "BodyClosure", "BodyCalls", "BodyWrapped"} {
		list += toy + "\t" + f + "\tbody\n"
	}
	if err := os.WriteFile(bodiesFile, []byte(list+toy+"\ttrusted\ttrusted\n"+toy+"\tnamed\tnames\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	defer func() { bodiesFile = "" }()
	badAndOK(t, toy, 6, []string{td + "toywhole/table"}, nil)
}

func TestOptions(t *testing.T) {
	toy := td + "toyoptions"
	optionList, callerList = []string{toy + ".C.Opts=" + toy + ".With"}, []string{toy + ".dial=" + toy + ".New"}
	defer func() { optionList, callerList = nil, nil }()
	badAndOK(t, toy, 13, nil, []string{toy + ".Never"})
}

func badAndOK(t *testing.T, toy string, want int, of, calls []string) {
	wholeProgram = true
	defer func() { wholeProgram = false }()
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax}, toy)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatal(err)
	}
	n := 0
	for _, f := range pkgs[0].Types.Scope().Names() {
		bad := strings.HasPrefix(f, "Bad")
		if !bad && !strings.HasPrefix(f, "OK") {
			continue
		}
		n++
		options, callers = nil, nil
		if got := run(pkgs, nil, []string{toy + "." + f}, nil, false, "", nil, calls, nil, nil, of); (got == 1) != bad || got > 1 {
			t.Error(f, got)
		}
	}
	options, callers = nil, nil
	if n != want {
		t.Error("functions", n)
	}
}

// -carriers (carriers.go): a Read function holds the flag set that keeps V's address, or a value of it, or stores V (-var-stores); a Clean one does none of these.
func TestCarriers(t *testing.T) {
	carrierNames, typeOnlyNames = []string{"*flag.durationValue", "flag.Value", "flag.boolFlag"}, []string{"reflect.TypeOf"}
	varStores = true
	defer func() { carrierNames, typeOnlyNames, varStores = nil, nil, false }()
	check(t, td+"toycarriers", 8, 4)
}

// Step 1: a leak in what the entries reach fails every root; OKEntry has none; LeakCut's leak is in a cut edge.
func TestCarrierLeaks(t *testing.T) {
	toy := td + "toycarriersleak"
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax}, toy)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatal(err)
	}
	carrierNames, typeOnlyNames = []string{"*flag.durationValue", "flag.Value", "flag.boolFlag"}, []string{"reflect.TypeOf"}
	defer func() { carrierNames, typeOnlyNames, entryNames, entryCuts = nil, nil, nil, nil }()
	try := func(entry string, cuts []string) int {
		entryNames, entryCuts = []string{toy + "." + entry}, cuts
		return run(pkgs, []string{toy + ".V"}, []string{toy + ".CleanFormat"}, nil, false, "", nil)
	}
	n := 0
	for _, f := range pkgs[0].Types.Scope().Names() {
		if strings.HasPrefix(f, "Leak") {
			n++
			if got := try(f, nil); got != 1 {
				t.Error("missed", f, got)
			}
		}
	}
	if n != 7 {
		t.Error("functions", n)
	}
	if got := try("OKEntry", nil); got != 0 {
		t.Error("OKEntry", got)
	}
	if got := try("LeakCut", []string{toy + ".LeakCut>" + toy + ".LeakAny"}); got != 0 {
		t.Error("LeakCut, cut", got)
	}
}

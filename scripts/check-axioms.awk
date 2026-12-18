# Validate the output of Lean's #print axioms before diffing or updating the snapshot.
/^'SchemaFits\.[^']+' does not depend on any axioms$/ {
    count++
    next
}

/^'SchemaFits\.[^']+' depends on axioms: \[[^][]+\]$/ {
    count++
    axioms = $0
    sub(/^.*: \[/, "", axioms)
    sub(/\]$/, "", axioms)
    n = split(axioms, names, /, /)
    for (i = 1; i <= n; i++) {
        if (names[i] !~ /^(propext|Classical\.choice|Quot\.sound)$/) {
            print "Unexpected axiom " names[i] " in " $1 > "/dev/stderr"
            failed = 1
        }
    }
    next
}

{
    print "Unexpected audit output: " $0 > "/dev/stderr"
    failed = 1
}

END {
    if (!count) {
        print "No theorem axiom reports found" > "/dev/stderr"
        failed = 1
    }
    exit failed
}

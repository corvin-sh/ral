Output out/demo.gif
Set Shell "bash"
Set FontSize 18
Set Width 1200
Set Height 640
Set Padding 20
Set TypingSpeed 35ms
Set Theme "Catppuccin Mocha"
Hide
Type "cd /work && cp /src/oversell.ral . && export PS1='$ ' && clear" Enter
Show
Type "# An inventory transition that forgets to check stock" Enter
Sleep 600ms
Type "grep -A3 'transition' oversell.ral" Enter
Sleep 2s
Type "ralc check --no-receipts oversell.ral" Enter
Sleep 4s
Type "# Add the missing guard" Enter
Type "sed -i 's/    require positive: q > 0;/&\n    require enough: row.stock >= q;/' oversell.ral" Enter
Sleep 800ms
Type "ralc check --no-receipts oversell.ral" Enter
Sleep 3s

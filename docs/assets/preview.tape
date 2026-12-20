Output out/preview.gif
Set Shell "bash"
Set FontSize 30
Set Width 1280
Set Height 640
Set Padding 50
Set Theme "Catppuccin Mocha"
Hide
Type "cp /src/oversell.ral /work/ && export PS1='' && clear && bash /src/preview.sh" Enter
Sleep 3s
Show
Sleep 500ms
Screenshot out/preview.png
